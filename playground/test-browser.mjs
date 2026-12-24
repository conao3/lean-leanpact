// Real Chromium smoke test. No Playwright install, debugging port, or external site.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, open, readFile, rm, writeFile } from "node:fs/promises";
import { createInterface } from "node:readline";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { setTimeout as pause } from "node:timers/promises";

const [binary, shot] = process.argv.slice(2);
if (!binary) throw Error("Usage: node playground/test-browser.mjs BINARY [DESKTOP_SCREENSHOT.png]");
const root = fileURLToPath(new URL(".", import.meta.url));
const tmp = await mkdtemp(join(tmpdir(), "sf-chrome-"));
const dir = await open(tmp);
// Chromium uses pathname sockets (~108 bytes on Linux). The short alias still
// points into our own scratch directory, even inside a deeply nested checkout.
const chromeTmp = process.platform === "linux" && tmp.length > 45 ? "/proc/" + process.pid + "/fd/" + dir.fd : tmp;
let server, chrome, sequence = 0, sessionId, wire = "";
const pending = new Map();
function call(method, params = {}, sid = sessionId) {
  const id = ++sequence;
  return new Promise((ok, no) => {
    // Cold CI runners can spend several seconds loading Chrome before it
    // reads the first command. Keep the shorter deadline for later checks.
    const timeout = method === "Target.createTarget" ? 90000 : 12500;
    const timer = setTimeout(() => { pending.delete(id); no(Error(method + " timed out")); }, timeout);
    pending.set(id, msg => { clearTimeout(timer); if (msg.error) no(Error(JSON.stringify(msg.error))); else ok(msg.result); });
    chrome.stdio[3].write(JSON.stringify({id, method, params, sessionId:sid}) + "\0");
  });
}
async function evaluate(expression) {
  const r = await call("Runtime.evaluate", {expression, returnByValue:true, awaitPromise:true});
  if (r.exceptionDetails) throw Error(r.exceptionDetails.exception?.description || r.exceptionDetails.text);
  return r.result.value;
}
async function waitFor(expr) {
  const deadline = Date.now() + 12000;
  while (Date.now() < deadline) { if (await evaluate(expr)) return; await pause(60); }
  throw Error("Not visible: " + expr + " | " + await evaluate("document.body.innerText.slice(-1000)"));
}
async function expect(state) {
  await waitFor("document.querySelector('#result')?.dataset.state === " + JSON.stringify(state));
}
async function stop(child) {
  if (!child || child.exitCode !== null || child.signalCode !== null) return;
  const exited = once(child, "exit");
  const force = setTimeout(() => child.kill("SIGKILL"), 5000);
  child.kill("SIGTERM");
  try { await exited; } finally { clearTimeout(force); }
}
try {
  server = spawn("python3", ["-B",join(root,"server.py"),"--bin",resolve(binary),"--port","0"],
    {stdio:["ignore","pipe","inherit"],env:{...process.env,TMPDIR:tmp}});
  const rows = createInterface({input:server.stdout});
  const [line] = await once(rows,"line");
  rows.close();
  const url = line.match(/http:\/\/127\.0\.0\.1:\d+/)?.[0];
  assert.ok(url, line);
  chrome = spawn(process.env.CHROMIUM || "chromium",["--headless","--disable-gpu",
    "--disable-background-networking","--disable-extensions","--disable-sync","--no-first-run",
    "--no-default-browser-check","--disable-dev-shm-usage","--remote-debugging-pipe",
    "--user-data-dir=" + join(tmp,"profile"), "about:blank"],
    {stdio:["ignore","ignore","inherit","pipe","pipe"],env:{...process.env,
      TMPDIR:chromeTmp, XDG_CACHE_HOME:join(tmp,"cache"),XDG_CONFIG_HOME:join(tmp,"config")}});
  function disconnected(reason) {
    for (const done of pending.values()) done({error:{message:String(reason)}});
    pending.clear();
  }
  chrome.once("exit", (code, signal) => disconnected("Chromium exited: " + (signal || code)));
  chrome.stdio[3].on("error", disconnected);
  chrome.stdio[4].on("error", disconnected);
  chrome.stdio[4].setEncoding("utf8").on("data", chunk => {
    wire += chunk; let end;
    while ((end = wire.indexOf("\0")) >= 0) {
      const msg = JSON.parse(wire.slice(0,end)); wire = wire.slice(end + 1);
      const done = pending.get(msg.id);
      if (done) { pending.delete(msg.id); done(msg); }
    }
  });
  const {targetId} = await call("Target.createTarget",{url:"about:blank"});
  await call("Browser.setDownloadBehavior", {behavior:"allow", downloadPath:tmp});
  ({sessionId} = await call("Target.attachToTarget",{targetId,flatten:true}));
  await call("Emulation.setDeviceMetricsOverride",{width:1280,height:1040,deviceScaleFactor:1,mobile:false});
  if (shot) await call("Emulation.setScrollbarsHidden", {hidden: true});
  await call("Page.navigate",{url});
  await expect("incompatible");
  const get = id => evaluate("document.getElementById(" + JSON.stringify(id) + ").textContent");
  const click = id => evaluate("document.getElementById(" + JSON.stringify(id) + ").click()");
  // Rendered text size in CSS pixels, including the scale of the SVG diagram.
  const legible = async () => assert.deepEqual(await evaluate(`Array.from(document.querySelectorAll("body *"))
    .filter(el => el.getClientRects().length && Array.from(el.childNodes).some(n => n.nodeType === 3 && n.data.trim()))
    .filter(el => parseFloat(getComputedStyle(el).fontSize) * (el.getScreenCTM?.().a ?? 1) < 12)
    .map(el => el.outerHTML)`), []);
  const choose = value => evaluate("preset.value=" + JSON.stringify(value) + ";preset.dispatchEvent(new Event('change'))");
  await legible();
  assert.deepEqual(JSON.parse(await get("code")), {nickname:null});
  assert.ok((await get("details")).includes("/properties/nickname/type"));
  assert.ok((await get("reason")).includes("optional"));
  assert.ok(await evaluate("document.querySelectorAll('#code span').length > 0"));
  if (shot) await writeFile(shot,Buffer.from((await call("Page.captureScreenshot",{format:"png"})).data,"base64"));
  await click("copy"); await waitFor("copy.textContent === 'Copied' || copy.textContent.includes('Ctrl/Cmd')");
  await click("clear"); await expect("waiting");
  assert.ok(await evaluate("witness.hidden && copy.hidden && !code.textContent"));
  await choose("age"); await expect("incompatible"); assert.equal(JSON.parse(await get("code")).age,17);
  assert.ok((await get("details")).includes("/properties/age/minimum"));
  await click("swap"); await expect("compatible");
  assert.ok(await evaluate("details.hidden && witness.hidden"));
  await choose("unknown"); await expect("unknown");
  await waitFor("!unsupported.hidden");
  await choose("widen"); await expect("compatible");
  const mode = name => evaluate("document.querySelector('button[data-mode=" + name + "]').click()");
  await choose("minimum"); await expect("incompatible");
  assert.equal(await get("code"), "7");
  assert.match(await get("minimum"), /Proved minimum/);
  await mode("diff"); await expect("incompatible");
  assert.equal(await get("res-title"), "Values gained and lost");
  assert.deepEqual(await evaluate("Array.from(document.querySelectorAll('#findings pre'), p=>p.textContent)"), ["10","21"]);
  await choose("equal"); await expect("compatible"); assert.equal(await get("res-title"), "Equivalent");
  await choose("unknown"); await expect("unknown");
  assert.ok((await get("findings")).includes("#/pattern"));
  await choose("widen"); await expect("incompatible"); assert.equal(await get("res-title"), "Widened");
  await mode("openapi"); await expect("incompatible");
  assert.match(await get("findings"), /POST \/pets/);
  assert.equal(await evaluate("document.querySelector('#findings pre').textContent"), "null");
  await choose("response"); await expect("incompatible");
  await waitFor("findings.textContent.includes('pending')");
  await choose("status"); await expect("incompatible");
  assert.match(await get("findings"), /response/);
  await mode("diff"); await expect("incompatible");
  assert.equal(await get("res-title"), "Widened");
  await mode("check"); await expect("incompatible");
  assert.equal(await get("code"), "7");
  await click("live"); // explicitly test manual mode and the keyboard shortcut
  await evaluate("old.value='{';old.dispatchEvent(new Event('input'))"); await expect("waiting");
  await call("Input.dispatchKeyEvent",{type:"keyDown",key:"Enter",code:"Enter",modifiers:2,windowsVirtualKeyCode:13});
  await expect("error");
  assert.match(await get("message"), /\(.+\)\./);
  await evaluate("old.value='{\"const\":9007199254740993123456789}';document.getElementById('new').value='false';old.dispatchEvent(new Event('input'))");
  await click("run"); await expect("incompatible");
  assert.equal(await get("code"),"9007199254740993123456789");
  for (const width of [900, 770, 640]) {
    await call("Emulation.setDeviceMetricsOverride",{width,height:900,deviceScaleFactor:1,mobile:false});
    await legible();
    assert.ok(await evaluate("document.documentElement.scrollWidth <= window.innerWidth"), width + " px overflows");
  }
  await call("Emulation.setDeviceMetricsOverride",{width:375,height:780,deviceScaleFactor:1,mobile:true});
  await legible();
  assert.ok(await evaluate("document.documentElement.scrollWidth <= window.innerWidth"));
  assert.ok(await evaluate("document.querySelector('#new').getBoundingClientRect().top > document.querySelector('#old').getBoundingClientRect().bottom"));
  assert.ok(await evaluate("!save.hidden"));
  await mode("diff"); await expect("waiting");
  assert.ok(await evaluate("save.hidden && findings.hidden"));
  await evaluate("old.value='{\"const\":9007199254740993123456789}';document.getElementById('new').value='false'");
  await click("run"); await expect("incompatible");
  assert.equal(await evaluate("document.querySelector('#findings pre').textContent"),"9007199254740993123456789");
  assert.ok(await evaluate("document.documentElement.scrollWidth <= window.innerWidth"));
  await click("save");
  const download = join(tmp, "leanpact-diff.json");
  const deadline = Date.now() + 10000;
  let report;
  while (true) {
    try { report = await readFile(download, "utf8"); break; }
    catch (err) {
      if (err.code !== "ENOENT" || Date.now() >= deadline) throw err;
      await pause(75);
    }
  }
  assert.equal(JSON.parse(report).change, "narrowed");
  assert.match(report, /"counterexample"\s*:\s*9007199254740993123456789\s*[,}]/);
  await mode("openapi"); await click("run"); await expect("incompatible");
  assert.ok(await evaluate("document.documentElement.scrollWidth <= window.innerWidth"));
  await mode("check");
  await evaluate("const dt=new DataTransfer();dt.items.add(new File(['false'],'demo.json'));const inp=document.getElementById('old-file');inp.files=dt.files;inp.dispatchEvent(new Event('change'))");
  await waitFor("old.value==='false'");
  await click("run"); await expect("compatible");
  console.log("Chromium: all modes, minima, file input, report download, JSON precision, keyboard and mobile layout passed.");
} finally {
  await stop(chrome); await stop(server); await dir.close();
  // Chrome helpers can finish writing the profile after the main process exits.
  // Retry transient filesystem errors only within our private mkdtemp directory.
  await rm(tmp, {recursive:true, force:true, maxRetries:8, retryDelay:100});
}
