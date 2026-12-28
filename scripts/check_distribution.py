#!/usr/bin/env python3
"""Offline distribution smoke tests. Pass the path to a real compiled Leanpact."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
from unittest.mock import patch
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import textwrap

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('release', ROOT / 'packaging/release.py')
release = importlib.util.module_from_spec(spec)
spec.loader.exec_module(release)

def check_workflows():
    lock_text = (ROOT / '.github/workflows/actions.lock').read_text(encoding='utf-8')
    locked = {}
    current = None
    in_workflows = False
    for line in lock_text.splitlines():
        if line.startswith('workflows:'):
            in_workflows = True
            continue
        if in_workflows and line and not line.startswith(' '):
            break
        if not in_workflows:
            continue
        m_wf = re.match(r"^\s{4}'([^']+)':\s*$", line)
        if m_wf:
            current = m_wf.group(1)
            locked[current] = []
            continue
        m_act = re.match(r"^\s{8}-\s+'([^']+)'\s*$", line)
        if m_act and current:
            locked[current].append(m_act.group(1))
    wf_files = sorted((ROOT / '.github/workflows').glob('*.yml'))
    assert {'.github/workflows/' + p.name for p in wf_files} == set(locked), locked
    for wf in wf_files:
        rel = '.github/workflows/' + wf.name
        text = wf.read_text(encoding='utf-8')
        used = sorted({m.group(1) for m in re.finditer(r'^\s*-\s*uses:\s*([^\s#]+)', text, re.M)})
        assert used == sorted(locked[rel]), (rel, used, locked[rel])
    rel_yml = (ROOT / '.github/workflows/release.yml').read_text(encoding='utf-8')
    assert 'VERSION_FILES: ' + ' '.join(release.VERSION_FILES) in rel_yml
    assert 'macos-latest' not in rel_yml and 'npm@latest' not in rel_yml

def check_action_tag(t, ver):
    """Run the release step that publishes the Action tag against a local remote."""
    rel_yml = (ROOT / '.github/workflows/release.yml').read_text(encoding='utf-8')
    step = rel_yml.split('- name: Commit the released digests and push only the Action tag\n        run: |\n')[1]
    script = textwrap.dedent(re.match(r'(?: {10}.*\n|\n)+', step).group())
    remote, work = t / 'remote.git', t / 'action-tag'
    env = dict(os.environ, HOME=str(t), GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull, VERSION=ver)
    def git(*args, cwd=work):
        return subprocess.check_output(['git', *args], cwd=cwd, env=env, text=True, stderr=subprocess.DEVNULL).strip()
    git('init', '--bare', '-b', 'master', str(remote), cwd=t)
    git('init', '-b', 'master', str(work), cwd=t)
    for name in ('packaging', 'action'):
        shutil.copytree(ROOT / name, work / name)
    shutil.copy(ROOT / 'action.yml', work)
    git('add', '.')
    git('-c', 'user.name=t', '-c', 'user.email=t@example.test', 'commit', '-m', 'release')
    git('remote', 'add', 'origin', str(remote))
    git('push', 'origin', 'master')
    env['SHA'] = git('rev-parse', 'HEAD')
    sums = {release.name(ver, target): c * 64 for target, c in zip(release.TARGETS, 'abc')}
    (work / 'dist').mkdir()
    def run(rows):
        git('checkout', '-f', '--detach', env['SHA'])
        (work / 'dist/SHA256SUMS').write_text(''.join(h + '  ' + n + '\n' for n, h in rows.items()))
        return subprocess.run(['bash', '-c', script], cwd=work, env=env, capture_output=True, text=True)
    assert run({'other.tar.gz': 'a' * 64}).returncode != 0 and not git('tag', cwd=remote)
    first = run(sums)
    assert first.returncode == 0, (first.stdout, first.stderr)
    tag = f'v{ver}-action'
    assert git('tag', cwd=remote) == tag and git('rev-parse', 'master', cwd=remote) == env['SHA']
    assert git('rev-parse', tag + '^{commit}^', cwd=remote) == env['SHA']
    assert git('diff', '--name-only', 'master', tag, cwd=remote) == 'packaging/npm/checksums.json'
    assert json.loads(git('show', tag + ':packaging/npm/checksums.json', cwd=remote)) == sums
    published = git('rev-parse', tag, cwd=remote)
    git('tag', '-d', tag)
    assert run(sums).returncode == 0 and git('rev-parse', tag, cwd=remote) == published
    assert run({n: 'd' * 64 for n in sums}).returncode != 0 and git('rev-parse', tag, cwd=remote) == published
    print('OK: Action tag embeds the released digests, leaves master unchanged and can be rerun', flush=True)

def main(binary):
    binary = Path(binary).resolve(strict=True)
    check_workflows()
    target = {('Linux','x86_64'):'linux-x64', ('Darwin','arm64'):'macos-arm64',
              ('Windows','amd64'):'windows-x64',('Windows','x86_64'):'windows-x64'}[(platform.system(),platform.machine().lower())]
    npm = 'npm.cmd' if os.name == 'nt' else 'npm'
    ver = release.versions()
    assert subprocess.check_output([binary,'--version'], text=True).strip() == 'leanpact '+ver
    with tempfile.TemporaryDirectory() as work:
        t=Path(work); sub=t/'version-fixture'
        for name in release.VERSION_FILES:
            out=sub/name; out.parent.mkdir(parents=True, exist_ok=True); shutil.copy(ROOT/name,out)
        # Simulate the native Python environment after a Git Bash Elan setup.
        elan = t / 'Elan Home'
        proxy = elan / 'bin' / 'lean.exe'
        proxy.parent.mkdir(parents=True)
        proxy.touch()
        with patch.dict(os.environ, ELAN_HOME=str(elan), PATH=''):
            assert release.windows_lean() == proxy
        old=release.versions(sub)
        bumped = old.rsplit('.',1)[0]+'.'+str(1+int(old.rsplit('.',1)[1]))
        assert release.bump('patch',sub) == bumped
        spec = sub / 'docs/specification.md'
        assert f'rev = "v{bumped}"' in spec.read_text(encoding='utf-8')
        spec.write_text(spec.read_text(encoding='utf-8').replace(f'rev = "v{bumped}"', 'rev = "v0.0.0"'), encoding='utf-8')
        try:
            release.versions(sub)
            raise AssertionError('Expected specification version drift to fail')
        except ValueError:
            pass
        print('OK: version-only patch and metadata agreement', flush=True)
        archive=release.archive(target,binary,t,ver)
        release.smoke(ver,target,t,tmp=t)
        with archive.open('rb') as fh: digest = hashlib.file_digest(fh,'sha256').hexdigest()
        subprocess.run(['node',ROOT/'packaging/test-action.cjs',binary,ROOT,t,ver,archive,digest],check=True)
        pkg=t/'npm'; shutil.copytree(ROOT/'packaging/npm',pkg); shutil.copy(ROOT/'LICENSE',pkg/'LICENSE')
        (pkg/'checksums.json').write_text(json.dumps({archive.name:digest}))
        env=dict(os.environ, npm_config_cache=str(t/'npm-cache'), npm_config_offline='true',
                 npm_config_update_notifier='false', npm_config_audit='false',npm_config_fund='false')
        pack=json.loads(subprocess.check_output([npm,'pack','--ignore-scripts','--json','--pack-destination',t],cwd=pkg,env=env))
        tarball=t/pack[0]['filename']
        # npm treats "dist/name.tgz" as a GitHub shorthand without the "./".
        dist = t / 'dist'
        dist.mkdir()
        shutil.copy(tarball, dist)
        subprocess.run([npm, 'publish', '--dry-run', '--ignore-scripts', '--access', 'public',
                        f'./dist/conao3-leanpact-{ver}.tgz'], cwd=t, check=True, env=env)
        with tarfile.open(tarball) as tf:
            assert {x.name for x in tf} == {'package/'+x for x in ['package.json','README.md','LICENSE','checksums.json','lib/native.cjs','bin/leanpact.cjs']}
        installed=t/'installed'; installed.mkdir()
        subprocess.run([npm,'install','--offline','--ignore-scripts','--no-save',tarball],cwd=installed,env=env,check=True)
        # Stub only HTTPS transport, never the binary or its comparison result.
        bootstrap=t/'transport.cjs'
        bootstrap.write_text("const fs=require('node:fs');const {Readable}=require('node:stream');global.fetch=async u=>{if(String(u)!==process.env.EXPECT_URL)throw Error('Unexpected download');return new Response(Readable.toWeb(fs.createReadStream(process.env.ARCHIVE)));};")
        launch=installed/'node_modules/@conao3/leanpact/bin/leanpact.cjs'
        cache=t/'cache'
        node_env=dict(env,XDG_CACHE_HOME=str(cache),ARCHIVE=str(archive),
                      EXPECT_URL='https://github.com/conao3/lean-leanpact/releases/download/v'+ver+'/'+archive.name)
        out=subprocess.check_output(['node','--require',bootstrap,launch,'--version'],env=node_env,text=True)
        assert out.strip() == 'leanpact '+ver
        # No transport on a second run; cached real native binary must preserve exit status and witness.
        r=subprocess.run(['node',launch,'check','--json',ROOT/'examples/age-17.json',ROOT/'examples/age-18.json'],
                         env=node_env,stdout=subprocess.PIPE)
        assert r.returncode == 1 and json.loads(r.stdout)['counterexample']=={'age':17}
        # Incomplete cache directory (e.g. interrupted previous unpack) must auto-recover.
        partial_cache = t / 'partial-cache'
        partial_dst = partial_cache / 'leanpact' / digest
        partial_dst.mkdir(parents=True)
        if os.name != 'nt':
            (partial_cache / 'leanpact').chmod(0o700)
            partial_dst.chmod(0o700)
        (partial_dst / 'LICENSE').write_text('partial\n')
        partial_env = dict(node_env, XDG_CACHE_HOME=str(partial_cache))
        out = subprocess.check_output(['node', '--require', bootstrap, launch, '--version'], env=partial_env, text=True)
        assert out.strip() == 'leanpact ' + ver
        # Reject unexpected archive members during extraction.
        tampered_dir = t / 'tampered'
        tampered_dir.mkdir()
        extra_file = tampered_dir / 'unexpected.txt'
        extra_file.write_text('extra\n')
        dummy_bin = tampered_dir / 'stub-bin'
        dummy_bin.write_bytes(b'stub')
        tampered_archive = release.archive(target, dummy_bin, tampered_dir, ver, extra={'unexpected.txt': extra_file})
        with tampered_archive.open('rb') as fh:
            tampered_digest = hashlib.file_digest(fh, 'sha256').hexdigest()
        tampered_check = subprocess.run(
            ['node', '--require', bootstrap, '-e',
             "const {obtain}=require(process.argv[1]);obtain(process.argv[2],{sha:process.argv[3],tmp:process.argv[4]})"
             ".then(()=>process.exit(1),e=>{if(!/Invalid archive member/.test(e.message))process.exit(2);});",
             str(installed / 'node_modules/@conao3/leanpact/lib/native.cjs'), ver, tampered_digest, str(tampered_dir)],
            env=dict(node_env, ARCHIVE=str(tampered_archive)), capture_output=True, text=True)
        assert tampered_check.returncode == 0, (tampered_check.stdout, tampered_check.stderr)
        if os.name != 'nt':
            import signal
            # Reject insecure POSIX cache directory permissions.
            insecure_cache = t / 'insecure-cache'
            (insecure_cache / 'leanpact').mkdir(parents=True)
            (insecure_cache / 'leanpact').chmod(0o755)
            bad_perm = subprocess.run(['node', launch, '--version'],
                                      env=dict(node_env, XDG_CACHE_HOME=str(insecure_cache)),
                                      capture_output=True, text=True)
            assert bad_perm.returncode == 3 and 'mode 0700' in bad_perm.stderr, bad_perm.stderr
            # Signal termination reports signal name on stderr and exits 128 + sigNum.
            sig_cache = t / 'sig-cache'
            sig_dst = sig_cache / 'leanpact' / digest
            sig_dst.mkdir(parents=True)
            (sig_cache / 'leanpact').chmod(0o700)
            sig_dst.chmod(0o700)
            sig_bin = sig_dst / 'leanpact'
            sig_bin.write_text('#!/bin/sh\nkill -TERM $$\n')
            sig_bin.chmod(0o755)
            sig_run = subprocess.run(['node', launch, '--version'],
                                     env=dict(node_env, XDG_CACHE_HOME=str(sig_cache)),
                                     capture_output=True, text=True)
            assert sig_run.returncode == 128 + signal.SIGTERM, (sig_run.returncode, sig_run.stderr)
            assert 'leanpact: terminated by SIGTERM' in sig_run.stderr, sig_run.stderr
        action_env=dict(node_env, INPUT_MODE='check', INPUT_VERSION=ver, INPUT_SHA256=digest,
                        INPUT_OLD='examples/age-17.json', INPUT_NEW='examples/age-18.json',
                        INPUT_COMMENT='false', INPUT_TOKEN='', GITHUB_EVENT_NAME='pull_request',
                        GITHUB_WORKSPACE=str(ROOT), RUNNER_TEMP=str(t),
                        GITHUB_STEP_SUMMARY=str(t/'summary'), GITHUB_OUTPUT=str(t/'output'))
        a = subprocess.run(['node','--require',bootstrap,ROOT/'action/index.cjs'],env=action_env,
                           capture_output=True,text=True)
        assert a.returncode==1 and '::error title=leanpact::' in a.stdout, (a.stdout, a.stderr)
        assert (t/'output').read_text().strip()=='result=incompatible'
        assert '"counterexample"' in (t/'summary').read_text() and '"age":17' in (t/'summary').read_text()
        # An unknown verdict passes with a warning when the step only fails on incompatible.
        unsupported = dict(action_env, INPUT_OLD='examples/unsupported-regex.json')
        for fail_on, code, level in [('', 2, 'error'), ('incompatible', 0, 'warning')]:
            a = subprocess.run(['node', '--require', bootstrap, ROOT / 'action/index.cjs'],
                               env=dict(unsupported, **{'INPUT_FAIL-ON': fail_on}), capture_output=True, text=True)
            assert a.returncode == code and f'::{level} title=leanpact::Comparison is unknown.' in a.stdout, (a.stdout, a.stderr)
        # A tagged Action commit verifies the download without fetching SHA256SUMS.
        tagged = t / 'tagged'
        for name in ('packaging', 'action'):
            shutil.copytree(ROOT / name, tagged / name)
        (tagged / 'packaging/npm/checksums.json').write_text(json.dumps({archive.name: digest}))
        a = subprocess.run(['node', '--require', bootstrap, tagged / 'action/index.cjs'],
                           env=dict(action_env, INPUT_SHA256=''), capture_output=True, text=True)
        assert a.returncode == 1 and 'Comparison is incompatible.' in a.stdout, (a.stdout, a.stderr)
        check_action_tag(t, ver)
        print('OK: release archive, npm pack + offline install, checked download, cache, real witness and action entrypoint')
        # Exercise manifest and formula assembly with clearly synthetic foreign-target fixtures.
        for platform_target in release.TARGETS:
            if platform_target!=target:
                (t/release.name(ver,platform_target)).write_bytes(('synthetic package assembly fixture: '+platform_target).encode())
        stage=t/'release-staging'; stage.mkdir()
        fake_head = 'a' * 40
        before = os.environ.copy()
        try:
            os.environ.update(env)
            release.prepare(ver,t,stage,git_head=fake_head)
        finally:
            os.environ.clear()
            os.environ.update(before)
        with tarfile.open(t / f'conao3-leanpact-{ver}.tgz') as tf:
            packed_pkg = json.loads(tf.extractfile('package/package.json').read().decode('utf-8'))
            assert packed_pkg.get('gitHead') == fake_head, packed_pkg
        formula=(t/'leanpact.rb').read_text()
        assert '@VERSION@' not in formula and '@linux-x64@' not in formula and '@macos-arm64@' not in formula
        manifest=json.loads((stage/'npm'/'checksums.json').read_text())
        assert len(manifest)==3 and manifest[archive.name]==digest
        lines=(t/'SHA256SUMS').read_text().splitlines()
        assert len(lines)==3 and all(line==manifest[n]+'  '+n for line,n in zip(lines,sorted(manifest)))
        print('OK: checksum manifest, populated Homebrew formula, staged npm packaging (foreign artifacts are fixtures)')

if __name__=='__main__':
    main(sys.argv[1])
