#!/usr/bin/env node
'use strict';
const {spawnSync} = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {version} = require('../package.json');
const sums = require('../checksums.json');
const {artifact, filename, obtain} = require('../lib/native.cjs');
function verifyCacheDir(dir) {
  const st = fs.lstatSync(dir);
  if (!st.isDirectory()) throw Error('Cache path is not a directory: ' + dir);
  if (process.platform !== 'win32') {
    if (typeof process.getuid === 'function' && st.uid !== process.getuid()) {
      throw Error('Cache directory is not owned by the current user: ' + dir);
    }
    if ((st.mode & 0o777) !== 0o700) {
      throw Error('Cache directory must have mode 0700: ' + dir);
    }
  }
}
async function main(){
  const name=artifact(version), sha=sums[name];
  if (!/^[a-f0-9]{64}$/.test(sha || '')) throw Error('This development checkout has no release manifest. Build with Lake or use a published package.');
  const cacheRoot = process.env.XDG_CACHE_HOME || (process.platform === 'win32' ? process.env.LOCALAPPDATA : null) || path.join(os.homedir(),'.cache');
  const root=path.join(cacheRoot,'leanpact');
  fs.mkdirSync(root,{recursive:true,mode:0o700});
  verifyCacheDir(root);
  const dst=path.join(root,sha), bin=path.join(dst,filename);
  if (!fs.existsSync(bin)) {
    const {dir}=await obtain(version,{sha,tmp:root});
    try {
      if (!fs.existsSync(bin) && fs.lstatSync(dst,{throwIfNoEntry:false})) {
        fs.rmSync(dst,{recursive:true,force:true});
      }
      fs.renameSync(dir,dst);
    }
    catch(e) { fs.rmSync(dir,{force:true,recursive:true}); if(!fs.existsSync(bin)) throw e; }
  }
  verifyCacheDir(dst);
  if (!fs.lstatSync(bin).isFile()) throw Error('Cached binary is not a regular file');
  const r=spawnSync(bin,process.argv.slice(2),{stdio:'inherit',shell:false});
  if (r.error) throw r.error;
  if (r.signal) {
    console.error('leanpact: terminated by ' + r.signal);
    const sigNum = os.constants.signals[r.signal];
    process.exitCode = typeof sigNum === 'number' ? 128 + sigNum : 3;
    return;
  }
  process.exitCode=r.status ?? 3;
}
main().catch(e=>{console.error('leanpact: '+e.message);process.exitCode=3;});
