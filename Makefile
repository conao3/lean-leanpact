# Run the targets inside the dev shell: `nix develop -c make check`.

BIN := .lake/build/bin/leanpact
LEAN_SOURCES := Leanpact.lean Leanpact Main.lean Tests.lean Audit.lean scripts/TestUnicode.lean

.PHONY: build
build:
	lake build --wfail

.PHONY: test
test: build
	lake test

# End-to-end CLI tests, cross-checked against python-jsonschema.
.PHONY: cli-test
cli-test: build
	python3 -I scripts/check_cli.py $(BIN)
	python3 -I scripts/check_gate.py $(BIN)
	python3 -I scripts/check_core.py $(BIN)
	python3 -I scripts/check_changes.py $(BIN)
	python3 -I scripts/check_diff.py $(BIN)
	python3 -I scripts/check_integer.py $(BIN)
	python3 -I scripts/check_minimal.py $(BIN)
	lake env lean -DwarningAsError=true --run scripts/TestUnicode.lean
	python3 -I scripts/check_witness.py $(BIN)
	python3 -I scripts/check_diagnostic.py $(BIN)
	python3 -I scripts/check_openapi.py $(BIN)
	python3 -I scripts/check_playground.py $(BIN)

.PHONY: distribution-test
distribution-test: build
	python3 -I scripts/check_distribution.py $(BIN)

.PHONY: browser-test
browser-test: build
	node playground/test-browser.mjs $(BIN)

# The page in site/. The committed Wasm engine must match native Lean.
.PHONY: engine-check
engine-check:
	lake build Leanpact.Diff --wfail
	node site/engine/check.mjs site/src/engine/engine.mjs

.PHONY: site-check
site-check: engine-check
	cd site && pnpm install --frozen-lockfile && pnpm run check && pnpm run build

.PHONY: site-browser-test
site-browser-test:
	node site/scripts/test-browser.mjs

# Pinned official JSON Schema Test Suite (Draft 2020-12) validation.
.PHONY: suite-test
suite-test: build
	python3 -I scripts/check_suite.py $(BIN)

# Ensure the active Lean compiler matches lean-toolchain.
.PHONY: check-toolchain
check-toolchain:
	@python3 -I -c 'import pathlib, re, subprocess, sys; raw = pathlib.Path("lean-toolchain").read_text().strip(); ver = raw.split(":")[-1].lstrip("v"); out = subprocess.check_output(["lean", "--version"], text=True).strip(); sys.exit(0 if re.search(r"\bversion\s+" + re.escape(ver) + r"\b", out) else (sys.stderr.write(f"Lean toolchain mismatch: expected {ver} from {raw}, got: {out}\n") or 1))'

# Reject forbidden proof shortcuts and require every public theorem to be audited.
.PHONY: check-source
check-source:
	@set -eu; \
	if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|native_decide|bv_decide)([^[:alnum:]_]|$$)|(^|[[:space:]])axiom[[:space:]]' \
		$(LEAN_SOURCES); then \
		printf 'Forbidden proof or declaration syntax\n' >&2; \
		exit 1; \
	fi
	python3 -I scripts/check_theorems.py

# Check sources with leankeel and compare `#print axioms` with audit.expected.
.PHONY: keel
keel: build
	leankeel --output text source check-source --config leankeel.toml --paths $(LEAN_SOURCES)

.PHONY: audit-axioms
audit-axioms: check-source keel
	@set -eu; \
	output=$$(mktemp "$${TMPDIR:-/tmp}/leanpact-audit.XXXXXX"); \
	trap 'rm -f "$$output"' EXIT; \
	lake env lean -DwarningAsError=true Audit.lean > "$$output"; \
	awk -f scripts/check-axioms.awk "$$output"; \
	diff -u audit.expected "$$output"

# Regenerate audit.expected after adding theorems.
.PHONY: audit-update
audit-update: check-source build
	lake env lean -DwarningAsError=true Audit.lean > audit.expected
	awk -f scripts/check-axioms.awk audit.expected

.PHONY: format
format:
	treefmt

.PHONY: format-check
format-check:
	treefmt --ci

.PHONY: check
check: check-toolchain format-check audit-axioms test cli-test suite-test distribution-test

# Mutation testing is a separate, opt-in dependency graph.
.PHONY: audit
audit:
	lake -d audit build --wfail
