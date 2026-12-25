.PHONY: all tools build laws graph verify bench install
CC ?= cc
T = .build/tools
all: build
$(T)/%: tools/%.c tools/tool.h
	@mkdir -p $(T)
	@$(CC) -std=c11 -O2 -Wall -Wextra -Werror -o $@ $<
tools: $(T)/build $(T)/law $(T)/graph $(T)/hardening $(T)/lang $(T)/journey $(T)/editor $(T)/bench $(T)/compile $(T)/paper $(T)/install
build: $(T)/build
	$(T)/build
laws: build $(T)/law
	$(T)/law examples
# one program through its phases, for a gate of the graph
phases.%: $(T)/law
	@$(T)/law examples $*
graph: laws $(T)/graph
	-@GLEAN=.build/toolchain/bin/glean $(T)/graph graph.json --write docs/graph.md > .build/graph.txt; cat .build/graph.txt
	@! grep -E "^g([1-9]|1[0-3]) +open" .build/graph.txt     # what stood still stands. the nodes after g13 are open until they are true
	$(T)/graph examples/said.json --refuses
verify: graph $(T)/hardening $(T)/lang $(T)/journey $(T)/editor
	$(T)/hardening
	$(T)/lang
	$(T)/journey
	$(T)/editor "$$(lean --print-prefix)/bin/lean" .build/toolchain/bin/glean
bench: verify $(T)/bench $(T)/compile
	$(T)/bench
	$(T)/compile
install: build $(T)/install
	$(T)/install
