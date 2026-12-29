# macOS arm64 builds glean directly. retain the portable reference suite.
ifeq ($(shell uname -sm),Darwin arm64)
GLEAN_REFERENCE ?= 0
else
GLEAN_REFERENCE ?= 1
endif
ifeq ($(GLEAN_REFERENCE),0)
include standalone/native.mk

.PHONY: kit reference
kit: reproduce
	@set -eu; umask 077; export COPYFILE_DISABLE=1; \
	d=$$(mktemp -d "$(NATIVE)/kit.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	k="$$d/glean-native"; mkdir -p "$$k/standalone/evidence" "$$k/standalone/bootstrap"; \
	cp "$(APP)" "$$k/glean"; cp standalone/license standalone/notice "$$k"; \
	printf '%s\n' 'include standalone/native.mk' > "$$k/makefile"; \
	cp standalone/native.mk standalone/native.json standalone/proofs.md standalone/obligations.json "$$k/standalone"; \
	cp "$(IMAGE)" "$$k/standalone/bootstrap"; cp standalone/evidence/held--coded.out "$$k/standalone/evidence"; \
	find standalone/source standalone/proofs standalone/checks examples law/quantum -type f -name '*.glean' -print > "$$d/files"; \
	find standalone/deductions -type f ! -name '.*' -print >> "$$d/files"; \
	tar -cf "$$d/source" -T "$$d/files"; tar -xf "$$d/source" -C "$$k"; \
	(cd "$$k" && env -i ./glean --check standalone/source && env -i ./glean --run standalone/checks/joined.glean --coded); \
	tar -czf "$$d/kit.tar.gz" -C "$$d" glean-native; mv "$$d/kit.tar.gz" "$(NATIVE)/glean-native.tar.gz"; \
	echo "$(NATIVE)/glean-native.tar.gz"

reference:
	@$(MAKE) GLEAN_REFERENCE=1 verify
else
export GLEAN_REFERENCE
.PHONY: all tools build laws machine words alone stack library rules ports code quantum limbs graph verify bench install
CC ?= cc
T = .build/tools
all: build
$(T)/build: tools/library.h
$(T)/%: tools/%.c tools/tool.h
	@mkdir -p $(T)
	@$(CC) -std=c11 -O2 -Wall -Wextra -Werror -o $@ $< -lm
G = .build/toolchain/bin/glean
tools: $(T)/build $(T)/hardening $(T)/lang $(T)/journey $(T)/editor $(T)/words $(T)/alone $(T)/stack $(T)/libraries $(T)/rules $(T)/ports $(T)/code $(T)/quantum $(T)/limbs $(T)/bench $(T)/compile $(T)/paper $(T)/install
ifeq ($(shell uname -s),Darwin)
.PHONY: packable
$(T)/package: src/package.h
.build/package-main.o: src/package-main.c src/package.h
	@mkdir -p .build
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -c $< -o $@
packable: build $(T)/package .build/package-main.o
	$(AR) rcs .build/packable.a .build/package-main.o .build/machine.o .build/boundary.o .build/pbit_core.o
endif
build: $(T)/build
	$(T)/build
# Run the compiler through the seed once. Each following build uses the previous one.
.PHONY: self
self: $(T)/self
	@test -x "$(G)" || $(MAKE) -s build
	@$(T)/self "$(G)"
laws: build
	$(G) --laws examples
# every program that has a journey, out and back on the machine inside glean
machine:
	@$(G) --laws examples > .build/machine.txt; grep -E "^machine: |FAIL$$" .build/machine.txt
# the words of the machine, held against twice the width
words: $(T)/words
	@$(T)/words
# the whole of glean in real files, moved, and every program run by it with an empty environment
alone: $(T)/alone
	@$(T)/alone
# Check the five built-ins from the installed compiler, then the local device contracts.
library: $(T)/libraries
	$(G) --laws law/library
	@$(T)/libraries $(G)
stack: $(T)/stack
	@$(MAKE) -s library > .build/library.log 2>&1 || { cat .build/library.log; exit 1; }
	@$(T)/stack $(G)
# three journeys worked by hand from the rules alone: the key of a name, where a world stands, the root of the nest and the step
# of the cursor. each has to say the line the machine says
rules: $(T)/rules
	@$(T)/rules $(G)
# every program that stands on a port of the machine, by the machine and by three builds of the printed c, with one glass: one
# line, one film of light and one tape of sound, each the same read from either end
ports: $(T)/ports
	@$(T)/ports $(G)
# every program that has a journey, with its laws walked and with its laws done as the machine's own code: one line both ways,
# the same bytes of code written twice and kept in receipts/code.txt, and every stop in the same words. make code KEEP=1 keeps
# what is written now for this processor
code: $(T)/code
	@$(if $(KEEP),GLEAN_CODE_KEEP=1 )$(T)/code $(G)
# gates that glean has not seen, drawn by a holder that works them out another way: every word of every amplitude of examples/quantum.glean after
# every gate, walked and as the machine's own code. make quantum NUMBERS="7 2026" draws from other numbers
quantum: $(T)/quantum $(T)/limbs
	@$(G) --laws law/quantum
	@$(T)/limbs $(G) $(NUMBERS)
	@$(T)/quantum $(G) $(NUMBERS)
# numbers past a machine word that the laws under law/quantum have not seen, drawn by a holder that adds, takes away, multiplies
# and divides them another way: every limb of every answer, walked and as the machine's own code
limbs: $(T)/limbs
	@$(T)/limbs $(G) $(NUMBERS)
# one program through its phases, for a gate of the graph
phases.%:
	@$(G) --laws examples $*
graph: laws
	-@$(G) --graph graph.json --write docs/graph.md > .build/graph.txt; cat .build/graph.txt
	@! grep -E "^g([1-9]|1[0-6]|18|2[1-4]) +open" .build/graph.txt     # what stood still stands. the other nodes are open until they are true
	$(G) --graph examples/said.json --refuses
verify: graph $(T)/stack $(T)/ports $(T)/hardening $(T)/lang $(T)/journey $(T)/editor $(T)/words
	$(T)/words
	$(T)/hardening
	$(T)/lang
	$(T)/journey
	$(T)/editor "$$(lean --print-prefix)/bin/lean" .build/toolchain/bin/glean
bench: verify $(T)/bench $(T)/compile
	$(T)/bench
	$(T)/compile
install: build $(T)/install
	$(T)/install

# arm64 virt board readbacks for the listed portless examples. use METAL_CASES="stage bridge" for the device cases.
.PHONY: metal metal-laws metal-readback
# the board is built by a clang that brings its own headers (stdint.h and the like). the clang inside a lean
# toolchain comes without them and is first on the path here, so the system's own clang is asked where there is one.
METAL_CC ?= $(if $(wildcard /usr/bin/clang),/usr/bin/clang,clang)
METAL_LD ?= ld.lld
METAL_QEMU ?= qemu-system-aarch64
metal-laws: build
	@set -e; checked=$$(mktemp -d); trap 'rm -rf "$$checked"' EXIT; \
	for proof in large_arena stack quantum_memory runtime_arithmetic light touch sound ports stage_ports bridge; do \
		LEAN_PATH="$$checked:$(CURDIR)/.build/lean" lean -DwarningAsError=true -o "$$checked/metal_$$proof.olean" "proofs/lean/metal_$$proof.lean"; \
	done
metal-readback: metal-laws
	@mkdir -p $(T)
	@$(CC) -std=c11 -O2 -Wall -Wextra -Werror -o $(T)/metal tools/metal.c .build/machine.o .build/boundary.o .build/pbit_core.o -lm -pthread
	@$(T)/metal $(G) "$(METAL_CC)" "$(METAL_LD)" "$(METAL_QEMU)" $(METAL_CASES)

# boot every stock program on the arm64 virt target, including both device geometries.
metal: override METAL_CASES := --all
metal: metal-readback

# Source and product cross the same page, a byte at a time or a page at once.
.PHONY: source-readback source-journey
source-readback: build
	@$(MAKE) -s source-journey
source-journey:
	@$(G) --laws compiler
	@$(G) --run compiler --walked
	@$(G) --run compiler --coded
	@set -eu; d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
	mkdir -p "$$d/folder/sub"; : > "$$d/folder/empty.glean"; \
	printf 'x\n' > "$$d/folder/sub/a.glean"; \
	for input in compiler examples examples/bridge examples/refused.glean src/machine.glean stack library law/library law/quantum "$$d/folder"; do \
	  echo "$$input"; $(G) --source --pack "$$input" > "$$d/in"; \
	  $(G) --source "$$input" > "$$d/direct"; \
	  for width in 1 4096; do \
	    $(G) --source --frames $$width < "$$d/in" > "$$d/out"; cmp "$$d/direct" "$$d/out"; \
	    $(G) --source --restore $$width < "$$d/out" > "$$d/back"; cmp "$$d/in" "$$d/back"; \
	  done; \
	done; \
	printf 'GSC1\013\000\000\000\000\000\000\000empty.glean\000\000\000\000\000\000\000\000' > "$$d/want"; \
	printf '\013\000\000\000\000\000\000\000sub/a.glean\002\000\000\000\000\000\000\000x\001\n\000' >> "$$d/want"; \
	printf '\000\000\000\000\000\000\000\000' >> "$$d/want"; cmp "$$d/want" "$$d/out"; \
	head -c 67 "$$d/in" > "$$d/cut"; \
	if $(G) --source --frames 1 < "$$d/cut" > "$$d/kept" 2> "$$d/why"; then exit 1; fi; \
	test ! -s "$$d/kept"; grep 'code=11 .* retained=0 .*truncated source frame' "$$d/why"; \
	printf 'source: complete files returned, truncated input retained no product\n'

# One set of checked programs, linked into a single runner for each operating system.
.PHONY: host-frames host-mac host-windows host-linux host-musl host-reader hosted
HOSTED ?= .build/hosted
WIN_CC ?= x86_64-w64-mingw32-clang
MUSL_CC ?= clang
HOST_FLAGS = -std=c11 -O2 -Wall -Wextra -Werror -DGLEAN_HOSTED -Isrc -I.build
HOST_MACHINE = src/machine.c src/qbit/boundary.c src/pbit/pbit_core.c
host-frames: build $(T)/host-bundle
	@$(T)/host-bundle $(G) .build > .build/host-frames.tmp && mv .build/host-frames.tmp .build/host-frames.inc
	@mkdir -p "$(HOSTED)"
host-mac: host-frames
	@mkdir -p "$(HOSTED)/mac"
	$(CC) $(HOST_FLAGS) -x objective-c tools/hosted.c -x c $(HOST_MACHINE) -framework AppKit -framework AudioToolbox -o "$(HOSTED)/mac/runner"
host-windows: host-frames
	@mkdir -p "$(HOSTED)/windows"
	"$(WIN_CC)" $(HOST_FLAGS) -static -mno-red-zone -D_WIN32_WINNT=0x0602 -Wl,--no-insert-timestamp tools/hosted.c $(HOST_MACHINE) -luser32 -lgdi32 -lwinmm -o "$(HOSTED)/windows/runner.exe"
host-linux: host-frames
	@mkdir -p "$(HOSTED)/linux"
	$(CC) $(HOST_FLAGS) tools/hosted.c $(HOST_MACHINE) -lm -pthread -o "$(HOSTED)/linux/runner"
host-musl: host-frames
	@test -n "$(MUSL_ROOT)" && test -n "$(LINUX_UAPI)" || { echo 'set MUSL_ROOT and LINUX_UAPI' >&2; exit 2; }
	@mkdir -p "$(HOSTED)/linux"
	"$(MUSL_CC)" --target=x86_64-linux-musl -fuse-ld=lld -static -nostdlib -isystem "$(MUSL_ROOT)/include" -isystem "$(LINUX_UAPI)" $(HOST_FLAGS) \
	  "$(MUSL_ROOT)/lib/crt1.o" "$(MUSL_ROOT)/lib/crti.o" tools/hosted.c $(HOST_MACHINE) \
	  "$(MUSL_ROOT)/lib/libc.a" "$(MUSL_ROOT)/lib/crtn.o" -o "$(HOSTED)/linux/runner"
host-reader: host-frames
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -I.build tools/host-read.c -o $(T)/host-read -lm
hosted:
	@for os in mac windows linux; do for kind in matrix devices; do \
	  test -f "$(HOSTED)/$$os/$$kind/finished" || { echo "missing $$os/$$kind observation" >&2; exit 1; }; \
	done; done
	@$(MAKE) -s host-reader
	@$(T)/host-read "$(HOSTED)"

# Read the parser's production declarations and check the resulting rules in glean.
.PHONY: unrestricted
unrestricted: self
	@mkdir -p .build/grammar
	@lean -DwarningAsError=true --run lang/production.lean src/glean/speak.lean .build/grammar
	@cat lang/unrestricted.glean .build/grammar/rules.glean > .build/grammar.glean
	@set -eu; g=.build/native/glean; d=.build/grammar; \
	  env -i "$$g" --check .build/grammar.glean; \
	  env -i "$$g" --run .build/grammar.glean --walked > "$$d/walked"; \
	  env -i "$$g" --run .build/grammar.glean --coded > "$$d/coded"; \
	  sed '/^the laws:/d' "$$d/coded" > "$$d/trace"; cmp "$$d/walked" "$$d/trace"; \
	  env -i "$$g" --compile .build/grammar.glean > "$$d/unrestricted"; \
	  chmod 700 "$$d/unrestricted"; codesign -s - --timestamp=none -i org.glean.grammar "$$d/unrestricted"; \
	  codesign --verify --strict "$$d/unrestricted"; env -i "$$d/unrestricted" > "$$d/native"; \
	  cmp "$$d/native" "$$d/walked"; grep '^certify_unrestricted: .*returned$$' "$$d/native"
endif
