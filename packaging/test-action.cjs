'use strict';
const assert=require('node:assert/strict');
const {spawnSync}=require('node:child_process');
const fs=require('node:fs');
const path=require('node:path');
const {check,expectedDigest,verdictPolicy,render,workspaceFile,prNumber,comment,formatError,errorCode}=require('../action/index.cjs');
const {artifact,parseSums,obtain}=require('./npm/lib/native.cjs');
(async()=>{
  const [binary,root,tmp,version,file,hash]=process.argv.slice(2);
  const a=workspaceFile(root,'examples/age-17.json'), b=workspaceFile(root,'examples/age-18.json');
  assert.equal(check(binary,'check',b,a).code,0);
  const difference = check(binary,'diff',b,a);
  assert.equal(difference.code,1);
  assert.ok(render(difference).includes('Change: widened'));
  const failed=check(binary,'check',a,b);
  assert.equal(failed.code,1);assert.deepEqual(failed.obj.counterexample,{age:17});
  const p=workspaceFile(root,'examples/openapi/pets-old.yaml');
  assert.equal(check(binary,'openapi',p,p).code,0);
  assert.throws(()=>workspaceFile(root,'../outside'));
  assert.throws(()=>workspaceFile(root,binary));
  assert.throws(()=>check(binary,'not-a-mode',a,b));
  assert.match(render(failed),/counterexample/);
  assert.ok(render(failed).includes('    New schema  #/properties/age/minimum'));
  const changed = check(binary,'openapi',p,workspaceFile(root,'examples/openapi/pets-new.json'));
  assert.ok(render(changed).includes('    POST /pets  request  parameters/query:limit'));
  assert.ok(render({obj:{result:'incompatible'},raw:'9999999999999999999\n<!-- injected -->'}).includes('    9999999999999999999\n    <!-- injected -->'));
  // Unknown output renders reasonCode and top-8 unsupported items with overflow notice.
  const unsup=check(binary,'check',workspaceFile(root,'examples/unsupported-regex.json'),a);
  assert.equal(unsup.code,2);
  const renderedUnsup=render(unsup);
  assert.ok(renderedUnsup.includes('    Reason code: unsupported-keyword'),renderedUnsup);
  assert.ok(renderedUnsup.includes('    Unsupported in old: #/properties/email/pattern'),renderedUnsup);
  const manyOld=Array.from({length:10},(_,i)=>'#/old/'+i);
  const manyNew=['#/new/0','#/new/1'];
  const syntheticUnknown=render({
    obj:{result:'unknown',message:'a schema uses keywords outside the supported subset',reasonCode:'unsupported-keyword',unsupported:{old:manyOld,new:manyNew}},
    raw:'{"result":"unknown"}'
  });
  assert.ok(syntheticUnknown.includes('    Reason code: unsupported-keyword'),syntheticUnknown);
  assert.ok(syntheticUnknown.includes('    Unsupported in old: #/old/7'),syntheticUnknown);
  assert.ok(!syntheticUnknown.includes('    Unsupported in old: #/old/8'),syntheticUnknown);
  assert.ok(syntheticUnknown.includes('    (2 more in old; see JSON report.)'),syntheticUnknown);
  assert.ok(syntheticUnknown.includes('    Unsupported in new: #/new/1'),syntheticUnknown);
  // The offline registry resolves external references in check and diff.
  const registry=path.join(tmp,'registry.json'), remote=path.join(tmp,'remote.json');
  fs.writeFileSync(registry,JSON.stringify({'https://example.test/int.json':{type:'integer'}}));
  fs.writeFileSync(remote,JSON.stringify({$ref:'https://example.test/int.json'}));
  assert.equal(check(binary,'check',remote,remote).obj.result,'unknown');
  assert.equal(check(binary,'check',remote,remote,registry).obj.result,'compatible');
  assert.equal(check(binary,'diff',remote,remote,registry).obj.change,'equivalent');
  fs.writeFileSync(registry,'{"https://example.test/x":1e10001}');
  for (const mode of ['check','diff']) {
    const limited=render(check(binary,mode,remote,remote,registry));
    assert.ok(limited.includes('    Unsupported in registry: # (number exponent'),limited);
  }
  for (const [failOn,failing] of [['unknown',['incompatible','unknown','error']],['incompatible',['incompatible','error']],['never',['error']]]) {
    for (const verdict of ['compatible','incompatible','unknown','error']) {
      const level=failing.includes(verdict) ? 'error' : verdict==='compatible' ? 'notice' : 'warning';
      assert.deepEqual(verdictPolicy(verdict,failOn),{failed:level==='error',level},failOn+' '+verdict);
    }
  }
  assert.throws(()=>verdictPolicy('compatible','constructor'),{code:'E_FAIL_ON'});
  // An explicit digest wins over the embedded one, which applies only to its own version.
  const embedded={[artifact('1.2.3')]:hash};
  assert.equal(expectedDigest('1.2.3','pinned',embedded),'pinned');
  assert.equal(expectedDigest('1.2.3','',embedded),hash);
  assert.equal(expectedDigest('1.2.4','',embedded),'');
  // Error formatting preserves safe error codes while stripping CR/LF, %, control chars, ::, and bounding length <= 200.
  const ctrl = String.fromCharCode(0, 27);
  const injected=formatError(new Error('Native archive checksum mismatch\r\n%0A::warning title=pwn::injected' + ctrl + '[31m ' + 'x'.repeat(300)));
  assert.ok(injected.startsWith('::error title=leanpact::'),injected);
  assert.ok(injected.includes('E_CHECKSUM:'),injected);
  assert.ok(injected.length<=200,`Expected <= 200 chars, got ${injected.length}`);
  assert.ok(!/[\r\n%]/.test(injected),injected);
  assert.ok(!injected.slice('::error title=leanpact::'.length).includes('::'),injected);
  assert.equal(errorCode(new Error('Cannot fetch release archive: HTTP 404')),'E_FETCH');
  assert.equal(errorCode(new Error('No native binary for linux/arm64')),'E_PLATFORM');
  const badModeRun=spawnSync(process.execPath,[path.join(root,'action/index.cjs')],{
    env:{...process.env,INPUT_MODE:'bad%0A::error::boom'},encoding:'utf8'
  });
  assert.equal(badModeRun.status,3);
  assert.ok(badModeRun.stderr.includes('E_MODE: Unsupported mode'),badModeRun.stderr);
  for (const [env,message] of [
    [{'INPUT_FAIL-ON':'always'},'E_FAIL_ON: fail-on must be'],
    [{INPUT_MODE:'openapi',INPUT_REGISTRY:'registry.json'},'E_REGISTRY: registry requires mode'],
  ]) {
    const run=spawnSync(process.execPath,[path.join(root,'action/index.cjs')],{env:{...process.env,...env},encoding:'utf8'});
    assert.equal(run.status,3);
    assert.ok(run.stderr.includes(message),run.stderr);
  }
  assert.equal(prNumber({number:2,pull_request:{head:{repo:{full_name:'x/y'}},base:{repo:{full_name:'a/b'}}}},'a/b'),null);
  let calls=[];
  const same={number:2,pull_request:{head:{repo:{full_name:'a/b'}},base:{repo:{full_name:'a/b'}}}};
  // Case 1: GITHUB_TOKEN / App fallback when GET /user returns 403 -> matches github-actions[bot].
  global.fetch=async (url,opts)=>{
    calls.push([String(url),opts.method]);
    if (String(url)==='https://api.github.com/user') return new Response('forbidden',{status:403});
    return Response.json(opts.method==='GET'?[{id:101,user:{id:41898282,login:'github-actions[bot]'},body:'<!-- leanpact:compatibility:v1 -->\nprevious'}]:{});
  };
  await comment(same,'a/b','test-token','new summary');
  assert.deepEqual(calls.map(c=>c[1]),['GET','GET','PATCH']);
  assert.ok(calls[2][0].endsWith('/issues/comments/101'));
  // Case 2: PAT token where GET /user succeeds -> updates the PAT user's own existing comment.
  calls=[];
  global.fetch=async (url,opts)=>{
    calls.push([String(url),opts.method]);
    if (String(url)==='https://api.github.com/user') return Response.json({id:77777,login:'pat-bot'});
    return Response.json(opts.method==='GET'?[
      {id:101,user:{id:41898282,login:'github-actions[bot]'},body:'<!-- leanpact:compatibility:v1 -->\nbot comment'},
      {id:202,user:{id:77777,login:'pat-bot'},body:'<!-- leanpact:compatibility:v1 -->\npat comment'}
    ]:{});
  };
  await comment(same,'a/b','pat-token','updated summary');
  assert.deepEqual(calls.map(c=>c[1]),['GET','GET','PATCH']);
  assert.ok(calls[2][0].endsWith('/issues/comments/202'));
  calls=[];await comment({},'a/b','test-token','unused');assert.equal(calls.length,0);
  const art=artifact(version);assert.throws(()=>artifact('../invalid'));
  assert.equal(parseSums(hash+'  '+art)[art],hash);assert.throws(()=>parseSums(hash+'  '+art+'\n'+hash+'  '+art));
  global.fetch=async()=>new Response(Buffer.from('bad archive'));
  await assert.rejects(obtain(version,{sha:hash,tmp}),/checksum mismatch/);
  console.log('OK: native comparisons, output, path/mode limits, comment policy and checksum rejection');
})().catch(e=>{console.error(e);process.exitCode=1;});
