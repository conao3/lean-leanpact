#!/usr/bin/env bash
# Rebuild site/src/engine from the Lean sources of this checkout.
# Run from the repository root: nix develop .#wasm -c bash site/engine/build.sh
set -euo pipefail
root=$(pwd)
work="$root/.lake/wasm"
mkdir -p "$work"
export EM_CACHE="$work/cache"
export JOBS="${JOBS:-4}"
[[ $(lean --version) == 'Lean (version 4.35.0,'* ]]
: "${UV_INCLUDE:?Set UV_INCLUDE to the directory containing uv.h}"

lake build --wfail Leanpact
lake env lean -c "$work/Bridge.c" site/engine/Bridge.lean

cd "$work"
if [[ ! -f lean.tar.gz ]]; then
  curl --retry 2 -fsSL https://codeload.github.com/leanprover/lean4/tar.gz/refs/tags/v4.35.0 -o lean.tar.gz.part
  mv lean.tar.gz.part lean.tar.gz
fi
echo '6747b099d03d3675f2716e7cf5924a16bfbf75822b13a3d36f51f933ffcc307b  lean.tar.gz' | sha256sum -c -
src=lean4-4.35.0/src
if [[ ! -f obj/.complete ]]; then
  rm -rf lean4-4.35.0 inc obj
  tar -xzf lean.tar.gz "$src"/{runtime,include,util,initialize} lean4-4.35.0/stage0/stdlib
  mkdir -p inc obj
  cp -r "$src/include/lean" inc/
  cp -f "$(lean --print-prefix)/include/lean/version.h" inc/lean/
  printf '#pragma once\n#include <lean/version.h>\n#define LEAN_IS_STAGE0 0\n' >inc/lean/config.h
  echo '#define LEAN_GITHASH "v4.35.0"' >inc/githash.h
  python3 - <<'PY'
from pathlib import Path

runtime = Path("lean4-4.35.0/src/runtime")
for file, old, new in [
    # List.nil is a scalar tag. On wasm32, boxing UInt32 allocates an object,
    # which lean_string_mk would otherwise follow as another List.cons.
    ("object.cpp", "obj_res  r = lean_box_uint32(0);", "obj_res  r = lean_box(0);"),
    # Match the stage0 IO declarations with erased world tokens.
    ("io.cpp", "lean_io_create_tempfile(lean_object * /* w */)", "lean_io_create_tempfile()"),
    ("io.cpp", "lean_io_create_tempdir(lean_object * /* w */)", "lean_io_create_tempdir()"),
]:
    path = runtime / file
    code = path.read_text()
    assert code.count(old) == 1, old
    path.write_text(code.replace(old, new))
PY
  # Fill the shared Emscripten cache once before compiling in parallel.
  echo 'int main(void) { return 0; }' >warm.c
  em++ -x c++ -fwasm-exceptions warm.c -o warm.mjs
  find "$src/runtime" -maxdepth 1 -name '*.cpp' ! -name mimalloc.cpp -print0 |
    xargs -0 -P"$JOBS" -I{} bash -c '
      em++ -std=c++20 -Oz -fwasm-exceptions -DLEAN_EMSCRIPTEN -DNDEBUG -Iinc \
        -Ilean4-4.35.0/src -I"$UV_INCLUDE" -c "$1" -o "obj/$(basename "$1").o"
    ' _ {}
  touch obj/.complete
fi
python3 "$root/site/engine/link.py" "$root"

cd "$root"
node site/engine/check.mjs "$work/engine.mjs"
mkdir -p site/src/engine
install -m644 "$work/engine.mjs" "$work/engine.wasm" site/src/engine/
