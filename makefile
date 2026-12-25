.PHONY: all build laws graph verify bench
all: build
build:
	python3 tools/build.py
laws: build
	python3 tools/law.py examples
graph: laws
	GLEAN=.build/toolchain/bin/glean python3 tools/graph.py graph.json --write docs/graph.md
	python3 tools/graph.py examples/said.json --refuses
verify: graph
	python3 tools/test_hardening.py
	python3 lang/test_lang.py
	python3 tools/journey.py
	python3 tools/editor.py "$$(lean --print-prefix)/bin/lean" .build/toolchain/bin/glean
bench: verify
	python3 tools/bench.py
	python3 tools/compile.py
