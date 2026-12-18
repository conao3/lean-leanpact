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
  state(data.result, titles[data.result], data.message);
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
      (data.unsupported[side] || []).map(value => side.toUpperCase() + " · " + value));
    if (rows.length) { $("unsupported").textContent = rows.join("\n"); $("unsupported").hidden = false; }
  }
}
function cancel() {
  clearTimeout(timer); controller?.abort(); return ++generation;
}
async function run() {
  const id = cancel();
  for (const [label, area] of [["Old",oldInput],["New",newInput]]) {
    try { JSON.parse(area.value); } catch {
      state("error", label + " schema is not JSON", "Complete the JSON document, then run the check again."); return;
    }
  }
  state("waiting","Checking the pair…","Running the native Lean checker.");
  controller = new AbortController();
  try {
    const response = await fetch("/api/check", {method:"POST", headers:{"Content-Type":"application/json"},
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
  oldInput.value = pretty(example.old); newInput.value = pretty(example.new);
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
loadPreset();
