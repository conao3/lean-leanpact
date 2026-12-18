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
const repo = 'https://github.com/conao3/lean-schemafits/releases/download';
const filename = process.platform === 'win32' ? 'schemafits.exe' : 'schemafits';
const semver = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;

function artifact(version) {
  if (!semver.test(version)) throw Error('Expected an exact X.Y.Z release version');
  const platform = targets[process.platform + '-' + process.arch];
  if (!platform) throw Error('No native binary for ' + process.platform + '/' + process.arch);
  return 'schemafits-v' + version + '-' + platform + '.tar.gz';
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
  const dir = await fsp.mkdtemp(path.join(options.tmp || os.tmpdir(), 'schemafits-'));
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
    execFileSync('tar', ['-xzf',archive,'-C',dir], {stdio:'pipe',timeout:120000});
    await fsp.unlink(archive);
    const binary = path.join(dir,filename);
    if (!(await fsp.lstat(binary)).isFile()) throw Error('No native executable in archive');
    return {dir, binary};
  } catch (err) {
    await fsp.rm(dir,{recursive:true,force:true}); throw err;
  }
}
module.exports = {artifact, filename, obtain, parseSums};
