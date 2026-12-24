"use strict";
const $ = id => document.getElementById(id);
const oldInput = $("old"), newInput = $("new"), preset = $("preset"), result = $("result");
const pretty = value => JSON.stringify(value, null, 2);
const object = (props, required = []) => ({type: "object", properties: props,
  ...(required.length ? {required} : {})});
const age = n => object({age: {type: "integer", minimum: n}}, ["age"]);
const examples = {
  optional: {
    old: {type: "object"}, new: object({nickname: {type: "string"}}),
    story: "An optional field sounds harmless. But what if an old value already uses that name?"
  },
  age: {old: age(17), new: age(18), story: "Raise the minimum age by one. Which old applicant stops fitting?"},
  widen: {old: {type: "integer", minimum: 10}, new: {type: "integer", minimum: 0},
    story: "Lower the minimum. A wider contract should keep every previously valid integer."},
  unknown: {old: {type: "string"}, new: {type:"string", pattern:"(?=abc)"},
    story: "Lookahead is outside the supported pattern language. Unknown is not a pass."}
};

const directions = {
  check: ["JSON SCHEMA / BACKWARD COMPATIBILITY", "Schema bench", "Direction: old ⊆ new",
    "Change a schema. Find out whether every old value still fits the new contract."],
  diff: ["JSON SCHEMA / EQUIVALENCE", "Compare both ways", "Directions: old ⊆ new and new ⊆ old",
    "Do two schemas describe the same values? Check what each side gained or lost."],
  openapi: ["OPENAPI / HTTP CONTRACTS", "API bench", "Requests: old ⊆ new, responses: new ⊆ old",
    "Compare OpenAPI 3.0 and 3.1 documents in JSON or YAML. Keep existing clients working."]
};
const sets = {
  check: [["optional","Optional field trap"],["age","Age gate: 17 → 18"],["widen","Widen a range"],
    ["minimum","Smallest counterexample"],["unknown","An unsupported pattern"]],
  diff: [["overlap","Overlapping ranges"],["equal","Equivalent definitions"],["widen","Widen a range"],
    ["age","Age gate: 17 → 18"],["unknown","An unsupported pattern"]],
  openapi: [["nullable","Nullable request"],["response","Response changed"],["status","Status ranges"]]
};
const responseDoc = (status, values) => ({
  openapi:"3.1.0", info:{title:"Orders", version:"1.0"},
  paths:{"/orders":{get:{responses:{[status]:{
    description:"Order state",content:{"application/json":{schema:{enum:values}}}
  }}}}}
});
const nullableDoc = (version, type) => [
  "openapi: " + version, "info: {title: Pets, version: '1.0'}", "paths:", "  /pets:",
  "    post:", "      requestBody:", "        required: true", "        content:",
  "          application/json:", "            schema: " + type,
  "      responses:", "        '201': {description: Created}"
].join("\n");
Object.assign(examples,{
  minimum:{old:{enum:[{plan:"enterprise",users:50},"preview",7]}, new:false,
    story:"The first value is large. Which rejected value has the lowest verified cost?"},
  overlap:{old:{type:"integer",minimum:10,maximum:20}, new:{type:"integer",minimum:15,maximum:25},
    story:"The window moved. Find a value lost on each side."},
  equal:{old:{type:"integer",exclusiveMinimum:0}, new:{type:"integer",minimum:1},
    story:"Different spelling, same set of integers. Check both directions to establish equivalence."},
  nullable:{old:nullableDoc("3.0.3","{type: string, nullable: true}"),new:nullableDoc("3.1.0","{type: string}"),
    story:"A client still submits null. Will a 3.1 migration keep accepting it?"},
  response:{old:responseDoc("200",["paid"]),new:responseDoc("200",["paid","pending"]),
    story:"A new response state may surprise an old client. Responses are checked in reverse."},
  status:{old:responseDoc("200",["paid"]),new:responseDoc("2XX",["paid"]),
    story:"A whole class of success codes replaces a single status. Which response is new?"}
});
let mode, reportText;
const drafts = new Map();
function changeMode(next) {
  if (next === mode) return;
  if (mode) drafts.set(mode, [oldInput.value,newInput.value,preset.value,$("story").textContent]);
  mode = next;
  document.body.dataset.mode = mode;
  for (const b of document.querySelectorAll("[data-mode][type=button]")) {
    b.setAttribute("aria-pressed", String(b.dataset.mode === mode));
  }
  const [label,title,direction,lead] = directions[mode];
  $("experiment").textContent = label;
  $("work-title").textContent = title;
  $("direction").textContent = direction;
  $("lead").textContent = lead;
  for (const span of document.querySelectorAll(".noun")) span.textContent = mode === "openapi" ? "document" : "schema";
  const custom = new Option("Custom pair", "custom");
  custom.disabled = true;
  preset.replaceChildren(...sets[mode].map(([value,name]) => new Option(name,value)),custom);
  if (drafts.has(mode)) {
    [oldInput.value,newInput.value,preset.value,$("story").textContent] = drafts.get(mode);
    changed();
  } else {
    preset.value = sets[mode][0][0];
    loadPreset();
  }
}
for (const b of document.querySelectorAll(".modes button")) b.addEventListener("click", () => changeMode(b.dataset.mode));
for (const b of document.querySelectorAll("[data-load]")) {
  const area = $(b.dataset.load), input = $(b.dataset.load+"-file");
  b.addEventListener("click", () => input.click());
  input.addEventListener("change", async () => {
    const file = input.files[0];
    if (!file) return;
    input.value = "";
    const id = cancel();
    try {
      if (file.size > 24576) throw Error("The document exceeds 24 KiB.");
      const text = new TextDecoder("utf-8",{fatal:true}).decode(await file.arrayBuffer());
      if (id !== generation) return;
      area.value = text; custom(); area.focus();
    } catch (err) {
      if (id === generation) state("error","Could not load the document",err.message);
    }
  });
}
$("save").addEventListener("click", () => {
  if (!reportText) return;
  const link = document.createElement("a");
  link.href = URL.createObjectURL(new Blob([reportText+"\n"],{type:"application/json"}));
  link.download = "leanpact-"+mode+".json";
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href),1000);
});

// Slice each complete token subtree without converting numeric tokens to doubles.
function elements(src) {
  const t = tokens(src), values = [];
  let start = 1, depth = 0;
  for (let i = 1; i < t.length - 1; i++) {
    if (t[i] === "," && depth === 0) { values.push(t.slice(start,i).join("")); start = i + 1; }
    if (t[i] === "{" || t[i] === "[") depth++;
    if (t[i] === "}" || t[i] === "]") depth--;
  }
  if (start < t.length-1) values.push(t.slice(start,-1).join(""));
  return values;
}
function node(tag, text) {
  const el = document.createElement(tag);
  if (text !== undefined) el.textContent = text;
  return el;
}
function showFinding(title, detail, raw, label) {
  const article = node("article"), header = node("h3",title), tag = node("span",detail.result);
  tag.className = "tag"; tag.dataset.status = detail.result;
  header.append(tag); article.append(header);
  if (detail.location) article.append(node("p",detail.location));
  if (detail.statusCode !== undefined) article.append(node("p","Example HTTP status " + detail.statusCode));
  const explanation = detail.diagnostic?.reason || (detail.result === "compatible" ?
    "Every value fits in this direction." : detail.message);
  article.append(node("p",explanation));
  if (detail.diagnostic?.precise) article.append(node("p","Rejecting schema #" + detail.diagnostic.schemaPointer));
  if (Object.hasOwn(detail,"counterexample")) {
    const figure = node("figure");
    figure.append(node("figcaption",label),node("pre",member(raw,"counterexample")));
    article.append(figure);
  }
  if (detail.minimality?.proven) article.append(node("p","Proved minimum cost " + detail.minimality.cost));
  if (detail.unsupported) {
    const rows = ["old","new"].flatMap(side =>
      (detail.unsupported[side] || []).map(value => side.toUpperCase() + ": " + value));
    if (rows.length) {
      const figure = node("figure");
      figure.append(node("figcaption","UNSUPPORTED"),node("pre",rows.join("\n")));
      article.append(figure);
    }
  }
  $("findings").append(article); $("findings").hidden = false;
}
function detailsForMode(data,raw) {
  if (data.change && data.forward && data.reverse) {
    showFinding("Old → New",data.forward,member(raw,"forward"),"OLD VALUE LOST");
    showFinding("New → Old",data.reverse,member(raw,"reverse"),"NEW VALUE ADDED");
  }
  if (data.operationCounts && data.result !== "error") {
    const {old, new:after} = data.operationCounts;
    if (old || after) $("message").textContent += " (" + old + " old / " + after + " new operations)";
    const records = elements(member(raw,"findings"));
    data.findings.forEach((f,i) => showFinding(f.operation + " (" + f.direction + ")",f,records[i],
      f.direction === "request" ? "REJECTED OLD REQUEST" : "UNEXPECTED NEW RESPONSE"));
  }
  if (data.minimality?.proven) {
    $("minimum").hidden = false;
    $("minimum").textContent = "Proved minimum: witnessCost " + data.minimality.cost;
  }
  reportText = raw; $("save").hidden = false;
}

// Work on the original JSON token stream; JSON.parse/stringify rounds large numeric witnesses.
const tokens = src => src.match(/"(?:\\.|[^"\\])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null|[{}\[\]:,]/g) || [];
function member(src, name) {
  const t = tokens(src);
  for (let i = 1; i < t.length && t[i] !== "}";) {
    const key = JSON.parse(t[i++]); i++; // colon
    const start = i;
    let depth = 0;
    do {
      if (["[", "{"].includes(t[i])) depth++;
      if (["]", "}"].includes(t[i])) depth--;
      i++;
    } while (i < t.length && depth > 0);
    if (key === name) return t.slice(start, i).join("");
    if (t[i] === ",") i++;
  }
  return undefined;
}

let generation = 0, timer, controller, witnessText;
function state(kind, title, message) {
  result.dataset.state = kind;
  $("res-title").textContent = title;
  $("message").textContent = message;
  $("announce").textContent = title;
  $("details").hidden = $("witness").hidden = $("copy").hidden = $("unsupported").hidden = true;
  $("pointers").replaceChildren();
  $("findings").replaceChildren();
  $("findings").hidden = $("minimum").hidden = $("save").hidden = true;
  reportText = undefined;
  $("code").replaceChildren();
  $("copy").textContent = "Copy witness";
  witnessText = undefined;
}
function showWitness(raw) {
  const code = $("code");
  const frag = document.createDocumentFragment();
  const list = tokens(raw);
  for (let i = 0; i < list.length; ++i) {
    const token = list[i];
    if (token === ":" || token === ",") frag.append(token + " ");
    else if ("{}[]".includes(token)) frag.append(token);
    else {
      const span = document.createElement("span");
      span.className = token.startsWith('"') ? (list[i + 1] === ":" ? "key" : "quoted") : "literal";
      span.textContent = token;
      frag.append(span);
    }
  }
  code.replaceChildren(frag);
  witnessText = code.textContent;
  $("witness").hidden = $("copy").hidden = false;
}
function field(label, value) {
  const dt = document.createElement("dt"), dd = document.createElement("dd");
  dt.textContent = label; dd.textContent = value;
  $("pointers").append(dt, dd);
}
function render(data, raw) {
  const titles = {compatible:"Compatible", incompatible:"Breaking change",
    unknown:"Unknown", error:"Invalid input"};
  if (!Object.hasOwn(titles, data.result)) throw new Error("Unexpected verifier response.");
  const change = {equivalent:"Equivalent",widened:"Widened",narrowed:"Narrowed",
    incomparable:"Values gained and lost",different:"Different",unknown:"Unknown",error:"Invalid input"};
  state(data.result, change[data.change] || titles[data.result], data.message);
  detailsForMode(data,raw);
  const d = data.diagnostic;
  if (d?.reason) {
    $("details").hidden = false; $("reason").textContent = d.reason;
    for (const [label, val] of [["Schema", d.schemaPointer], ["Instance", d.instancePointer]]) {
      if (typeof val === "string") field(label, val || "(root)");
    }
    const source = member(raw, "diagnostic");
    for (const k of ["expected", "actual"]) {
      const value = source && member(source, k);
      if (value !== undefined && d.precise) field(k[0].toUpperCase() + k.slice(1), value);
    }
  }
  if (Object.hasOwn(data, "counterexample")) showWitness(member(raw, "counterexample"));
  if (data.unsupported) {
    const rows = ["old","new"].flatMap(side =>
      (data.unsupported[side] || []).map(value => side.toUpperCase() + ": " + value));
    if (rows.length) { $("unsupported").textContent = rows.join("\n"); $("unsupported").hidden = false; }
  }
}
function cancel() {
  clearTimeout(timer); controller?.abort(); return ++generation;
}
async function run() {
  const id = cancel();
  if (mode !== "openapi") for (const [label, area] of [["Old",oldInput],["New",newInput]]) {
    try { JSON.parse(area.value); } catch (err) {
      const detail = err instanceof Error && err.message ? " (" + err.message + ")" : "";
      state("error", label + " schema is not JSON", "Complete the JSON document, then run the check again" + detail + "."); return;
    }
  }
  state("waiting","Checking the pair…","Running the native Lean checker.");
  controller = new AbortController();
  try {
    const response = await fetch("/api/" + mode, {method:"POST", headers:{"Content-Type":"application/json"},
      body: JSON.stringify({old:oldInput.value,new:newInput.value}), signal:controller.signal, cache:"no-store"});
    const raw = await response.text();
    if (id !== generation) return;
    const data = JSON.parse(raw);
    if (!response.ok) throw new Error(data.error || "The server did not complete the check.");
    render(data, raw);
  } catch (error) {
    if (id === generation) state("error", "No verifier result", error.message);
  }
}
function changed() {
  cancel(); state("waiting", "Not checked", "Results are cleared whenever the inputs change.");
  if ($("live").checked) timer = setTimeout(run, 500);
}
function loadPreset() {
  const example = examples[preset.value];
  if (!example) return;
  const documentText = v => typeof v === "string" ? v : pretty(v);
  oldInput.value = documentText(example.old); newInput.value = documentText(example.new);
  $("story").textContent = example.story; changed();
}
function custom() {
  preset.value = "custom";
  $("story").textContent = "Edit either document to explore your own compatibility question.";
  changed();
}
[oldInput,newInput].forEach(area => area.addEventListener("input", custom));
$("run").addEventListener("click", run);
$("clear").addEventListener("click", () => { cancel(); state("waiting","Result cleared","Run another check, or edit a schema to start a new comparison."); });
preset.addEventListener("change", loadPreset);
$("live").addEventListener("change", () => { if ($("live").checked) run(); else clearTimeout(timer); });
$("swap").addEventListener("click", () => {
  [oldInput.value,newInput.value] = [newInput.value,oldInput.value]; custom();
});
$("copy").addEventListener("click", async () => {
  if (witnessText === undefined) return;
  try {
    await navigator.clipboard.writeText(witnessText);
    $("copy").textContent = "Copied"; $("announce").textContent = "Witness copied";
  } catch {
    const range = document.createRange(); range.selectNodeContents($("code"));
    const selection = window.getSelection(); selection.removeAllRanges(); selection.addRange(range);
    $("announce").textContent = "Witness selected. Use your browser’s Copy command.";
    $("copy").textContent = "Use Ctrl/Cmd+C";
  }
});
document.addEventListener("keydown", event => {
  if ((event.ctrlKey || event.metaKey) && event.key === "Enter") { event.preventDefault(); run(); }
});
changeMode("check");
