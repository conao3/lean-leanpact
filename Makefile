# Run the targets inside the dev shell: `nix develop -c make check`.

BIN := .lake/build/bin/schemafits
LEAN_SOURCES := SchemaFits.lean SchemaFits Main.lean Tests.lean Audit.lean

.PHONY: build test cli-test suite-test check-source keel audit-axioms audit audit-update format format-check check

build:
	lake build --wfail

test: build
	lake test

# End-to-end CLI tests, cross-checked against python-jsonschema.
cli-test: build
	python3 -I scripts/check_cli.py $(BIN)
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

# Pinned official JSON Schema Test Suite (Draft 2020-12) validation.
suite-test: build
	python3 -I scripts/check_suite.py $(BIN)

# Reject forbidden proof shortcuts and require every theorem to be audited.
check-source:
	@set -eu; \
	if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$$)|(^|[[:space:]])axiom[[:space:]]' \
		SchemaFits.lean SchemaFits Main.lean Tests.lean; then \
		printf 'Forbidden proof or declaration syntax\n' >&2; \
		exit 1; \
	fi
	@set -eu; missing=$$(for t in $$(grep -rhE '^theorem ' SchemaFits | sed -E 's/^theorem ([^ ]+).*/\1/'); do \
		grep -qE "^#print axioms SchemaFits\.((Examples|Recursive)\.)?$$t\$$" Audit.lean || echo "$$t"; \
	done); \
	if [ -n "$$missing" ]; then \
		printf 'Unaudited theorems (missing #print axioms in Audit.lean):\n%s\n' "$$missing" >&2; \
		exit 1; \
	fi

# Check sources with leankeel and compare `#print axioms` with audit.expected.
keel: build
	leankeel --output text source check-source --config leankeel.toml --paths $(LEAN_SOURCES)

audit-axioms: check-source keel
	@set -eu; \
	output=$$(mktemp ./audit.out.XXXXXX); \
	trap 'rm -f "$$output"' EXIT; \
	lake env lean -DwarningAsError=true Audit.lean > "$$output"; \
	awk -f scripts/check-axioms.awk "$$output"; \
	diff -u audit.expected "$$output"

# Regenerate audit.expected after adding theorems.
audit-update: check-source build
	lake env lean -DwarningAsError=true Audit.lean > audit.expected
	awk -f scripts/check-axioms.awk audit.expected

format:
	treefmt

format-check:
	treefmt --ci

check: format-check audit-axioms test cli-test suite-test distribution-test

# Mutation testing is a separate, opt-in dependency graph.
audit:
	lake -d audit build --wfail
