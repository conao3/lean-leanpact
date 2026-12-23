'use strict';
const fs = require('node:fs');
const fsp = fs.promises;
const os = require('node:os');
const path = require('node:path');
const {createHash} = require('node:crypto');
const {execFileSync} = require('node:child_process');
const {Readable, Transform} = require('node:stream');
const {pipeline} = require('node:stream/promises');

const targets = { 'linux-x64':'linux-x64', 'darwin-arm64':'macos-arm64', 'win32-x64':'windows-x64' };
const repo = 'https://github.com/conao3/lean-leanpact/releases/download';
const filename = process.platform === 'win32' ? 'leanpact.exe' : 'leanpact';
const semver = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;

function artifact(version) {
  if (!semver.test(version)) throw Error('Expected an exact X.Y.Z release version');
  const platform = targets[process.platform + '-' + process.arch];
  if (!platform) throw Error('No native binary for ' + process.platform + '/' + process.arch);
  return 'leanpact-v' + version + '-' + platform + '.tar.gz';
}
function parseSums(text) {
  const out = Object.create(null);
  for (const line of text.trim().split(/\r?\n/)) {
    const m = /^([a-f0-9]{64})  ([a-zA-Z0-9_.-]+)$/.exec(line);
    if (!m || out[m[2]]) throw Error('Malformed release checksums');
    out[m[2]] = m[1];
  }
  return out;
}
function allowedMember(entry, win) {
  if (!entry || entry.startsWith('/') || entry.startsWith('\\') || entry.split(/[\\/]/).includes('..')) return false;
  if (entry === filename || entry === 'LICENSE') return true;
  return win && (/^[\w.+-]+\.dll$/i.test(entry) || /^licenses\/LICENSE[\w.-]*$/i.test(entry));
}
async function verifyExtracted(dir, win) {
  const entries = await fsp.readdir(dir);
  for (const entry of entries) {
    const full = path.join(dir, entry);
    const st = await fsp.lstat(full);
    if (st.isFile() && (entry === filename || entry === 'LICENSE' || (win && /^[\w.+-]+\.dll$/i.test(entry)))) continue;
    if (win && entry === 'licenses' && st.isDirectory()) {
      for (const sub of await fsp.readdir(full)) {
        if (!/^LICENSE[\w.-]*$/i.test(sub) || !(await fsp.lstat(path.join(full, sub))).isFile()) {
          throw Error('Invalid archive member: licenses/' + sub);
        }
      }
      continue;
    }
    throw Error('Invalid archive member: ' + entry);
  }
  if (!entries.includes(filename) || !entries.includes('LICENSE')) throw Error('No native executable in archive');
}
async function obtain(version, options = {}) {
  const name = artifact(version);
  const base = repo + '/v' + version + '/';
  let expected = options.sha;
  if (options.remoteSums && !expected) {
    const res = await fetch(base + 'SHA256SUMS', {signal:AbortSignal.timeout(30000)});
    if (!res.ok) throw Error('Cannot fetch release SHA256SUMS: HTTP ' + res.status);
    expected = parseSums(await res.text())[name];
  }
  if (!/^[a-f0-9]{64}$/.test(expected || '')) throw Error('Missing native archive checksum for ' + name);
  const dir = await fsp.mkdtemp(path.join(options.tmp || os.tmpdir(), 'leanpact-'));
  try {
    const archive = path.join(dir, 'archive.tar.gz');
    const res = await fetch(base + name, {signal:AbortSignal.timeout(180000)});
    if (!res.ok || !res.body) throw Error('Cannot fetch release archive: HTTP ' + res.status);
    let size = 0;
    const hash = createHash('sha256');
    await pipeline(Readable.fromWeb(res.body), new Transform({transform(chunk, _, cb){
      size += chunk.length;
      if (size > 512 * 1024 * 1024) return cb(Error('Archive size limit exceeded'));
      hash.update(chunk); cb(null,chunk);
    }}), fs.createWriteStream(archive,{flags:'wx',mode:0o600}));
    if (hash.digest('hex') !== expected) throw Error('Native archive checksum mismatch');
    const win = process.platform === 'win32';
    const listed = execFileSync('tar', ['-tzf', 'archive.tar.gz'], {cwd:dir,encoding:'utf8',stdio:'pipe',timeout:120000})
      .split(/\r?\n/).filter(Boolean).map(s => s.replace(/^\.\//, ''));
    const seen = new Set();
    for (const member of listed) {
      if (win && member === 'licenses/') continue;
      if (seen.has(member) || !allowedMember(member, win)) throw Error('Invalid archive member: ' + member);
      seen.add(member);
    }
    execFileSync('tar', ['-xzf', 'archive.tar.gz'], {cwd:dir,stdio:'pipe',timeout:120000});
    await fsp.unlink(archive);
    await verifyExtracted(dir, win);
    const binary = path.join(dir,filename);
    if (!win) await fsp.chmod(binary, 0o755);
    return {dir, binary};
  } catch (err) {
    await fsp.rm(dir,{recursive:true,force:true}); throw err;
  }
}
module.exports = {artifact, filename, obtain, parseSums};
