.PHONY: all build laws verify bench
all: build
build:
	python3 tools/build.py
laws: build
	python3 tools/law.py examples
verify: laws
	python3 tools/journey.py
	python3 tools/editor.py "$$(lean --print-prefix)/bin/lean" .build/toolchain/bin/glean
bench: verify
	python3 tools/bench.py
	python3 tools/compile.py
