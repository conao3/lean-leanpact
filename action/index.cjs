'use strict';
const fs = require('node:fs');
const path = require('node:path');
const {spawnSync} = require('node:child_process');
const {artifact, obtain} = require('../packaging/npm/lib/native.cjs');
const embeddedSums = require('../packaging/npm/checksums.json');
const {version: defaultVersion} = require('../packaging/npm/package.json');
const marker='<!-- leanpact:compatibility:v1 -->';
const modes=['check','diff','openapi'];
const statuses=['compatible','incompatible','unknown','error'];
// Verdicts that leave the step green. An error always fails it.
const tolerated={unknown:['compatible'],incompatible:['compatible','unknown'],never:['compatible','unknown','incompatible']};
function fail(code, message) {
  const err = new Error(message);
  err.code = code;
  return err;
}
function errorCode(err) {
  if (typeof err?.code === 'string' && /^E_[A-Z_]+$/.test(err.code)) return err.code;
  const msg = typeof err?.message === 'string' ? err.message : '';
  if (/mode/i.test(msg)) return 'E_MODE';
  if (/workspace|regular document|ENOENT|EACCES|EISDIR/i.test(msg)) return 'E_PATH';
  if (/No native binary/i.test(msg)) return 'E_PLATFORM';
  if (/release version/i.test(msg)) return 'E_VERSION';
  if (/checksum/i.test(msg)) return 'E_CHECKSUM';
  if (/Cannot fetch|HTTP \d+/i.test(msg)) return 'E_FETCH';
  if (/archive|executable/i.test(msg)) return 'E_ARCHIVE';
  if (/checker/i.test(msg)) return 'E_CHECKER';
  return 'E_EXEC';
}
function formatError(err) {
  const code = errorCode(err);
  const raw = typeof err?.message === 'string' ? err.message : '';
  let ascii = '';
  for (let i = 0; i < raw.length; i++) {
    const c = raw.charCodeAt(i);
    ascii += (c >= 0x20 && c <= 0x7e && c !== 0x25) ? raw[i] : ' ';
  }
  const clean = ascii.replace(/::+/g, ':').replace(/\s+/g, ' ').trim();
  const detail = clean
    ? (code + ': ' + clean).slice(0, 130)
    : code + ': Check the release version, platform, input paths and permissions';
  return '::error title=leanpact::Unable to execute the comparison (' + detail + ').';
}
function workspaceFile(workspace, value) {
  if (!value || path.isAbsolute(value)) throw fail('E_PATH', 'Use workspace-relative document paths');
  const root=fs.realpathSync(workspace), file=fs.realpathSync(path.join(root,value));
  const rel=path.relative(root,file);
  if (!rel || rel==='..' || rel.startsWith('..'+path.sep) || path.isAbsolute(rel)) throw fail('E_PATH', 'Input is outside the workspace');
  const st=fs.statSync(file);
  if (!st.isFile() || st.size>16*1024*1024) throw fail('E_PATH', 'Expected a regular document of at most 16 MiB');
  return file;
}
// An explicit pin wins over the digest embedded in this commit. Without either,
// obtain() reads SHA256SUMS from the release.
function expectedDigest(version, pinned, sums=embeddedSums) {
  return pinned || sums[artifact(version)] || '';
}
function verdictPolicy(result, failOn) {
  if (!Object.hasOwn(tolerated, failOn)) throw fail('E_FAIL_ON', 'fail-on must be incompatible, unknown or never');
  if (!tolerated[failOn].includes(result)) return {failed:true,level:'error'};
  return {failed:false,level:result==='compatible' ? 'notice' : 'warning'};
}
function check(binary, mode, oldFile, newFile, registry) {
  if (!modes.includes(mode)) throw fail('E_MODE', 'mode must be check, diff or openapi');
  const env=Object.fromEntries(['SystemRoot','WINDIR','LANG','LC_ALL','TMPDIR','TEMP','TMP'].filter(k=>process.env[k]).map(k=>[k,process.env[k]]));
  const r=spawnSync(binary,[mode,'--json',...(registry?['--registry',registry]:[]),oldFile,newFile],{encoding:'utf8',timeout:90000,maxBuffer:2*1024*1024,env,shell:false});
  if (r.error || r.signal) throw fail('E_CHECKER', 'Native checker failed or exceeded its resource limit');
  const obj=JSON.parse(r.stdout);
  if (!statuses.includes(obj.result) || obj.result!==statuses[r.status]) throw fail('E_CHECKER', 'Unexpected checker output or exit code');
  return {obj,raw:r.stdout.trim(),code:r.status};
}
function appendUnsupportedList(lines, side, items) {
  if (!Array.isArray(items) || !items.length) return;
  for (const item of items.slice(0, 8)) {
    const registry = /^registry: (.*)$/s.exec(item);
    lines.push('Unsupported in ' + (registry ? 'registry: ' + registry[1] : side + ': ' + item));
  }
  if (items.length > 8) {
    lines.push('(' + (items.length - 8) + ' more in ' + side + '; see JSON report.)');
  }
}
function appendUnknownDetails(lines, source) {
  if (!source || typeof source !== 'object') return;
  if (typeof source.reasonCode === 'string' && source.reasonCode) {
    lines.push('Reason code: ' + source.reasonCode);
  }
  if (source.unsupported && typeof source.unsupported === 'object') {
    appendUnsupportedList(lines, 'old', source.unsupported.old);
    appendUnsupportedList(lines, 'new', source.unsupported.new);
  }
}
function render(result) {
  // Indented code cannot close a fence, form a mention, or inject an HTML tag.
  const {obj} = result;
  const lines = [];
  if (obj.change && obj.forward && obj.reverse) {
    lines.push('Change: ' + obj.change, obj.message,
      'Old to new: ' + obj.forward.result, 'New to old: ' + obj.reverse.result);
    if (obj.result === 'unknown') {
      if (obj.forward.result === 'unknown') appendUnknownDetails(lines, obj.forward);
      else if (obj.reverse.result === 'unknown' && typeof obj.reverse.reasonCode === 'string') {
        lines.push('Reason code: ' + obj.reverse.reasonCode);
      }
    }
  } else if (obj.diagnostic) {
    lines.push(obj.diagnostic.reason);
    if (obj.diagnostic.precise) {
      lines.push('New schema  #' + obj.diagnostic.schemaPointer);
      lines.push('Instance    #' + obj.diagnostic.instancePointer);
    }
  } else if (Array.isArray(obj.findings) && obj.findings.length) {
    for (const f of obj.findings.slice(0, 8)) {
      lines.push(f.operation + '  ' + f.direction + '  ' + f.location + '  ' + f.message);
    }
    if (obj.findings.length > 8) lines.push('More findings in the JSON report.');
  } else {
    if (obj.message) lines.push(obj.message);
    if (obj.result === 'unknown') appendUnknownDetails(lines, obj);
  }
  const detail = lines.join('\n').slice(0, 1600).replace(/[\u0000-\u0009\u000b-\u001f\u007f]/g,' ');
  const context = detail ? detail.split('\n').map(line=>'    '+line).join('\n')+'\n\n' : '';
  const snippet=result.raw.slice(0,9000).replace(/[\u0000-\u0008\u000b-\u001f\u007f]/g,' ').replace(/\r/g,'');
  return '### leanpact: '+result.obj.result+'\n\n'+context+snippet.split('\n').map(s=>'    '+s).join('\n')+
    (result.raw.length>9000?'\n\n(Output truncated.)':'')+'\n';
}
function prNumber(event, repo) {
  return event.pull_request?.head?.repo?.full_name===repo && event.pull_request?.base?.repo?.full_name===repo &&
    Number.isSafeInteger(event.number) && event.number>0 ? event.number : null;
}
async function comment(event, repo, token, body) {
  const number=prNumber(event,repo);
  if (!number || !token || !/^[\w.-]+\/[\w.-]+$/.test(repo)) return;
  const endpoint='https://api.github.com/repos/'+repo;
  const headers={authorization:'Bearer '+token,accept:'application/vnd.github+json','content-type':'application/json'};
  async function api(route,method='GET',data) {
    const r=await fetch(endpoint+route,{method,headers,redirect:'error',signal:AbortSignal.timeout(20000),body:data?JSON.stringify(data):undefined});
    if (!r.ok) throw Error('GitHub API returned HTTP '+r.status);
    return r.json();
  }
  const viewerId=await (async()=>{
    try {
      const r=await fetch('https://api.github.com/user',{method:'GET',headers,redirect:'error',signal:AbortSignal.timeout(20000)});
      if (!r.ok) return null;
      const me=await r.json();
      return Number.isSafeInteger(me?.id) && me.id>0 ? me.id : null;
    } catch { return null; }
  })();
  const isOwnUser=u=>viewerId!==null ? u?.id===viewerId : (u?.id===41898282 && u?.login==='github-actions[bot]');
  const collection='/issues/'+number+'/comments';
  for(let page=1;page<=20;page++) {
    const comments=await api(collection+'?per_page=100&page='+page);
    const previous=comments.find(c=>isOwnUser(c.user) && typeof c.body==='string' && c.body.startsWith(marker+'\n') && Number.isSafeInteger(c.id));
    if (previous) {await api('/issues/comments/'+previous.id,'PATCH',{body:marker+'\n'+body});return;}
    if (comments.length<100) {await api(collection,'POST',{body:marker+'\n'+body});return;}
  }
  console.log('Comment history exceeds scan limit; no comment written.');
}
async function main() {
  const input=k=>process.env['INPUT_'+k.toUpperCase()] || '';
  const mode=input('mode')||'check';
  if (!modes.includes(mode)) throw fail('E_MODE', 'Unsupported mode');
  const failOn=input('fail-on')||'unknown';
  verdictPolicy('compatible',failOn);
  if (input('registry') && mode==='openapi') throw fail('E_REGISTRY', 'registry requires mode check or diff');
  const oldFile=workspaceFile(process.env.GITHUB_WORKSPACE,input('old')), newFile=workspaceFile(process.env.GITHUB_WORKSPACE,input('new'));
  const registry=input('registry') ? workspaceFile(process.env.GITHUB_WORKSPACE,input('registry')) : undefined;
  const version=input('version')||defaultVersion;
  const {dir,binary}=await obtain(version,{sha:expectedDigest(version,input('sha256')),remoteSums:true,tmp:process.env.RUNNER_TEMP});
  let result;
  try {result=check(binary,mode,oldFile,newFile,registry);} finally {fs.rmSync(dir,{recursive:true,force:true});}
  const body=render(result);
  if (process.env.GITHUB_STEP_SUMMARY) fs.appendFileSync(process.env.GITHUB_STEP_SUMMARY,body);
  if (process.env.GITHUB_OUTPUT) fs.appendFileSync(process.env.GITHUB_OUTPUT,'result='+result.obj.result+'\n');
  // Only constant, allowlisted text enters runner workflow commands.
  const policy=verdictPolicy(result.obj.result,failOn);
  console.log('::'+policy.level+' title=leanpact::Comparison is '+result.obj.result+'. See the job summary for details.');
  if (input('comment')==='true' && process.env.GITHUB_EVENT_NAME==='pull_request' && input('token')) {
    try {await comment(JSON.parse(fs.readFileSync(process.env.GITHUB_EVENT_PATH,'utf8')),process.env.GITHUB_REPOSITORY,input('token'),body);}
    catch {console.log('Optional PR comment was not written; see the job summary.');}
  }
  process.exitCode=policy.failed ? result.code : 0;
}
if (require.main===module) main().catch(err=>{console.error(formatError(err));process.exitCode=3;});
module.exports={check,expectedDigest,verdictPolicy,render,workspaceFile,prNumber,comment,formatError,errorCode};
