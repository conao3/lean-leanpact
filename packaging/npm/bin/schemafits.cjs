#!/usr/bin/env node
'use strict';
const {spawnSync} = require('node:child_process');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const {version} = require('../package.json');
const sums = require('../checksums.json');
const {artifact, filename, obtain} = require('../lib/native.cjs');
async function main(){
  const name=artifact(version), sha=sums[name];
  if (!/^[a-f0-9]{64}$/.test(sha || '')) throw Error('This development checkout has no release manifest. Build with Lake or use a published package.');
  const cacheRoot = process.env.XDG_CACHE_HOME || (process.platform === 'win32' ? process.env.LOCALAPPDATA : null) || path.join(os.homedir(),'.cache');
  const root=path.join(cacheRoot,'schemafits');
  fs.mkdirSync(root,{recursive:true,mode:0o700});
  const dst=path.join(root,sha), bin=path.join(dst,filename);
  if (!fs.existsSync(bin)) {
    const {dir}=await obtain(version,{sha,tmp:root});
    try { fs.renameSync(dir,dst); }
    catch(e) { fs.rmSync(dir,{force:true,recursive:true}); if(!fs.existsSync(bin)) throw e; }
  }
  const r=spawnSync(bin,process.argv.slice(2),{stdio:'inherit',shell:false});
  if (r.error) throw r.error; process.exitCode=r.status ?? 3;
}
main().catch(e=>{console.error('schemafits: '+e.message);process.exitCode=3;});
