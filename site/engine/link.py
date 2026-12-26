"""Link the exported comparison without pulling Lean's elaborator into the page.

Run by build.sh from the work directory. Usage: link.py REPOSITORY_ROOT
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

root = Path(sys.argv[1])
stdlib = Path("lean4-4.35.0/stage0/stdlib")
sources = [Path("Bridge.c")]
for tree in (
    root / ".lake/build/ir/Leanpact",
    stdlib / "Init",
    stdlib / "Std",
    stdlib / "Lean/Data",
):
    sources.extend(sorted(tree.rglob("*.c")))

# Lean 4.35 emits one top-level declaration per line, with a function body
# continuing up to the next declaration. Values initialized at module startup
# need their initializer as well as the function using them.
declaration = re.compile(r"^(?:LEAN_EXPORT|static) (?:const )?\w+\*? (\w+)(.*)$", re.M)
symbol = re.compile(r"\b(?:_init_)?(?:lp?_|lean_|leanpact_web_)\w+")
assignment = re.compile(
    r"^(\w+) = _init_\1\(\);\n(?:lean_mark_persistent\(\1\);\n)?", re.M
)
providers, deps, values = {}, {}, {}
for path in sources:
    code = path.read_text()
    values.update((m[1], m[0]) for m in assignment.finditer(code))
    declarations = list(declaration.finditer(code))
    for i, m in enumerate(declarations):
        key, tail = m.groups()
        if tail.endswith(");") and tail.startswith("("):
            continue
        providers[key] = path
        if tail.endswith("{"):
            following = declarations[i + 1 :]
            end = following[0].start() if following else len(code)
            tail = code[m.end() : end].rsplit("\n}", 1)[0]
        deps[key] = sorted(set(symbol.findall(tail)))

seen, selected, initializers = set(), set(), []


def visit(key):
    if key in seen or key not in providers:
        return
    seen.add(key)
    selected.add(providers[key])
    for other in deps[key]:
        visit(other)
    if key in values:
        visit("_init_" + key)
        initializers.append(key)


sys.setrecursionlimit(20000)
for key in (
    "leanpact_web_diff",
    # Referenced by the C++ runtime.
    "lean_io_error_to_string",
    "lean_io_eprintln",
    "lean_stream_of_handle",
    "lean_list_to_array",
):
    visit(key)
print(len(selected), "modules", len(seen), "symbols", len(initializers), "values")

out = Path("build")
out.mkdir(exist_ok=True)


def compile_c(unit):
    stem, code = unit
    key = hashlib.sha256(code.encode()).hexdigest()[:16]
    copy = out / f"{stem}-{key}.c"
    obj = copy.with_suffix(".o")
    if not obj.exists():
        copy.write_text(code)
        partial = copy.with_suffix(".tmp.o")
        subprocess.run(
            ["emcc", "-Oz", "-fwasm-exceptions", "-DLEAN_EMSCRIPTEN", "-DNDEBUG"]
            + ["-Iinc", "-c", copy, "-o", partial],
            check=True,
        )
        partial.rename(obj)
    return obj


units = []
for path in sorted(selected):
    code = path.read_text().split("static bool _G_initialized")[0]
    for key in initializers:
        if providers[key] == path:
            code += f"void startup_{key}(void) {{\n{values[key]}}}\n"
    units.append((path.stem, code))
calls = "".join(
    f"extern void startup_{key}(void); startup_{key}();\n" for key in initializers
)
units.append(("startup", f"void initialize_values(void) {{\n{calls}}}\n"))
units.append(("bridge", (root / "site/engine/bridge.c").read_text()))
with ThreadPoolExecutor(max_workers=int(os.environ["JOBS"])) as pool:
    objects = list(pool.map(compile_c, units))
subprocess.run(
    [
        "em++",
        "-Oz",
        "-fwasm-exceptions",
        "--no-entry",
        "-sMODULARIZE=1",
        "-sEXPORT_ES6=1",
        "-sENVIRONMENT=web,worker,node",
        "-sALLOW_MEMORY_GROWTH=1",
        # Chromium rejects resizable buffers when TextDecoder decodes the ccall result.
        "-sGROWABLE_ARRAYBUFFERS=0",
        "-sSTACK_SIZE=4MB",
        "-sINITIAL_MEMORY=16MB",
        "-sMAXIMUM_MEMORY=268435456",
        "-sEXPORTED_RUNTIME_METHODS=ccall",
        "-sEXPORTED_FUNCTIONS=_diff",
        "-sFILESYSTEM=0",
        *sorted(Path("obj").glob("*.o")),
        *objects,
        "-o",
        "engine.mjs",
    ],
    check=True,
)
