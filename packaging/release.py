#!/usr/bin/env python3
"""Build deterministic native release archives and an npm manifest from tested assets."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGETS = ('linux-x64', 'macos-arm64', 'windows-x64')
VERSION_FILES = ('lakefile.toml', 'Main.lean', 'packaging/npm/package.json', 'docs/specification.md')
VERSION_PREFIXES = ('version = "', 'def version : String := "', '"version": "', 'rev = "v')
SEMVER = r'(?:0|[1-9]\d*)\.(?:0|[1-9]\d*)\.(?:0|[1-9]\d*)'

def name(ver, target):
    if not re.fullmatch(SEMVER, ver) or target not in TARGETS:
        raise ValueError('Invalid release version or target')
    return f'leanpact-v{ver}-{target}.tar.gz'

def versions(root=ROOT):
    lake, lean, npm, spec = (root / p for p in VERSION_FILES)
    values = [re.findall(r'^version = "(' + SEMVER + ')"$', lake.read_text(encoding='utf-8'), re.M),
              re.findall(r'^def version : String := "(' + SEMVER + ')"$', lean.read_text(encoding='utf-8'), re.M),
              [json.loads(npm.read_text(encoding='utf-8'))['version']],
              re.findall(r'^rev = "v(' + SEMVER + ')"$', spec.read_text(encoding='utf-8'), re.M)]
    if any(len(v) != 1 or v != values[0] for v in values):
        raise ValueError('Version metadata does not agree')
    return values[0][0]

def bump(kind, root=ROOT):
    old = versions(root)
    parts = [int(x) for x in old.split('.')]
    i = ['major', 'minor', 'patch'].index(kind)
    parts[i] += 1
    new = '.'.join(str(x if j <= i else 0) for j, x in enumerate(parts))
    for filename, prefix in zip(VERSION_FILES, VERSION_PREFIXES):
        p = root / filename
        text = p.read_text(encoding='utf-8')
        needle = prefix + old + '"'
        if text.count(needle) != 1:
            raise ValueError(f'Ambiguous version in {p}')
        p.write_text(text.replace(needle, prefix + new + '"'), encoding='utf-8', newline='\n')
    assert versions(root) == new
    return new

def windows_lean():
    # Git Bash can see Elan's POSIX PATH entry while Windows CreateProcess
    # cannot. Invoke the native proxy directly so lean-toolchain still applies.
    home = Path(os.environ.get('ELAN_HOME') or Path.home() / '.elan')
    proxy = home / 'bin' / 'lean.exe'
    if proxy.is_file():
        return proxy.absolute()
    lean = shutil.which('lean.exe')
    if lean:
        return Path(lean)
    raise FileNotFoundError(f'Cannot locate lean.exe under {home} or on PATH')


def archive(target, binary, dest, ver, extra=None):
    dest.mkdir(parents=True, exist_ok=True)
    archive_path = dest / name(ver, target)
    files = {'leanpact.exe' if target == 'windows-x64' else 'leanpact': binary,
             'LICENSE': ROOT / 'LICENSE'}
    if target == 'windows-x64':
        prefix = Path(subprocess.check_output([windows_lean(), '--print-prefix'], text=True).strip())
        if not (prefix / 'bin' / 'lean.exe').is_file():
            raise ValueError(f'Unexpected Lean installation at {prefix}')
        for folder in [prefix / 'bin', prefix / 'lib' / 'lean']:
            for dll in sorted(folder.glob('*.dll')):
                if dll.name in files and files[dll.name].read_bytes() != dll.read_bytes():
                    raise ValueError('Duplicate runtime DLL: '+dll.name)
                files[dll.name] = dll
        for p in sorted(prefix.glob('LICENSE*')):
            if p.is_file():
                files['licenses/'+p.name] = p
    if extra:
        files.update(extra)
    with archive_path.open('wb') as raw, gzip.GzipFile(filename='', fileobj=raw, mode='wb', mtime=0) as gz, tarfile.open(fileobj=gz, mode='w|', format=tarfile.USTAR_FORMAT) as tf:
        for key,p in sorted(files.items()):
            st = p.stat()
            ti = tarfile.TarInfo(key)
            ti.size, ti.mode, ti.mtime = st.st_size, (0o755 if p == binary else 0o644), 0
            with p.open('rb') as stream:
                tf.addfile(ti, stream)
    return archive_path

def unpack(path, dest, windows):
    exe = 'leanpact.exe' if windows else 'leanpact'
    dest.mkdir(parents=True, exist_ok=True)
    with tarfile.open(path) as tf:
        seen = set()
        for item in tf:
            if not item.isfile() or item.name in seen or not (
                item.name in (exe, 'LICENSE') or
                (windows and re.fullmatch(r'[\w.+-]+\.dll|licenses/LICENSE[\w.-]*', item.name, re.ASCII | re.I))):
                raise ValueError('Invalid archive member: '+item.name)
            seen.add(item.name)
            p = dest / item.name
            p.parent.mkdir(exist_ok=True)
            with tf.extractfile(item) as source, p.open('xb') as out:
                shutil.copyfileobj(source, out)
            p.chmod(0o755 if item.name == exe else 0o644)
        if not {exe, 'LICENSE'} <= seen:
            raise ValueError('Incomplete archive')
    return dest / exe

def smoke(ver, target, dest, tmp=None):
    with tempfile.TemporaryDirectory(dir=tmp) as work:
        exe = unpack(dest / name(ver, target), Path(work), target=='windows-x64')
        if subprocess.check_output([exe, '--version'], text=True).strip() != 'leanpact ' + ver:
            raise ValueError('Incorrect release binary')
        for command, old, new, expected in [
            ('check','age-18.json','age-17.json',0),('check','age-17.json','age-18.json',1),
            ('openapi','openapi/pets-old.yaml','openapi/pets-old.yaml',0)]:
            r = subprocess.run([exe,command,'--json',ROOT/'examples'/old,ROOT/'examples'/new],
                               stdout=subprocess.PIPE, check=False)
            if r.returncode != expected or json.loads(r.stdout)['result'] != ('incompatible' if expected else 'compatible'):
                raise ValueError('Unexpected native result for '+command)

def resolve_git_head(git_head=None):
    candidate = git_head or os.environ.get('SHA') or ''
    if not candidate:
        try:
            candidate = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, stderr=subprocess.DEVNULL).strip()
        except Exception:
            candidate = ''
    if candidate and not re.fullmatch(r'[0-9a-f]{40}', candidate):
        raise ValueError(f'Invalid git commit SHA: {candidate}')
    return candidate or None

def prepare(ver, dest, work, git_head=None):
    if versions()!=ver:
        raise ValueError('Worktree version mismatch')
    head_sha = resolve_git_head(git_head)
    sums = {}
    for target in TARGETS:
        n = name(ver, target)
        with (dest/n).open('rb') as f:
            sums[n] = hashlib.file_digest(f,'sha256').hexdigest()
    (dest/'SHA256SUMS').write_text(''.join(h+'  '+n+'\n' for n,h in sorted(sums.items())))
    # Work on a staging copy; source checkouts never contain fictitious checksums.
    npm = work/'npm'
    shutil.copytree(ROOT/'packaging/npm', npm)
    shutil.copy(ROOT/'LICENSE', npm/'LICENSE')
    if head_sha:
        pkg_meta = json.loads((npm/'package.json').read_text(encoding='utf-8'))
        pkg_meta['gitHead'] = head_sha
        (npm/'package.json').write_text(json.dumps(pkg_meta, indent=2) + '\n', encoding='utf-8')
    (npm/'checksums.json').write_text(json.dumps(sums,indent=2)+'\n')
    subprocess.run(['npm.cmd' if os.name=='nt' else 'npm','pack','--ignore-scripts','--pack-destination',str(dest.resolve())],cwd=npm,check=True)
    formula = (ROOT/'packaging/homebrew/leanpact.rb.in').read_text().replace('@VERSION@',ver)
    for t in ('linux-x64','macos-arm64'):
        formula=formula.replace('@'+t+'@',sums[name(ver,t)])
    (dest/'leanpact.rb').write_text(formula)

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('operation', choices=['bump','archive','smoke','prepare'])
    p.add_argument('--bump',choices=['major','minor','patch'])
    p.add_argument('--version')
    p.add_argument('--target',choices=TARGETS)
    p.add_argument('--binary',type=Path)
    p.add_argument('--dir',type=Path)
    p.add_argument('--work',type=Path)
    p.add_argument('--sha')
    a = p.parse_args()
    if a.operation=='bump': print(bump(a.bump))
    elif a.operation=='archive': print(archive(a.target,a.binary,a.dir,a.version))
    elif a.operation=='smoke': smoke(a.version,a.target,a.dir,a.work)
    elif a.operation=='prepare': prepare(a.version,a.dir,a.work,a.sha)
