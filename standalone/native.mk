# glean emits each image. macOS signs the file before execution.
.DEFAULT_GOAL := build
.PHONY: all build self reproduce verify graph laws library stack quantum proofs code
NATIVE = .build/native
APP = $(CURDIR)/$(NATIVE)/glean
IMAGE = standalone/bootstrap/glean-macos-arm64.gz
SEED ?=
export SEED
export LC_ALL = C
all build: self

# After an emitter change the first image can still carry the old emitter.
# The next two images must agree. Publish only the checked successor.
self:
	@set -eu; umask 077; \
	test "$$(uname -sm)" = "Darwin arm64" || { echo 'native target requires macOS arm64' >&2; exit 1; }; \
	mkdir -p "$(NATIVE)"; \
	d=$$(mktemp -d "$(NATIVE)/build.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	sign_image() { chmod 700 "$$1"; codesign -s - --timestamp=none -i org.glean.bootstrap "$$1"; codesign --verify --strict "$$1"; }; \
	g="$$SEED"; if test -z "$$g"; then \
	  gzip -dc "$(IMAGE)" > "$$d/seed"; sign_image "$$d/seed"; g="$$d/seed"; \
	fi; test -x "$$g"; \
	src=standalone/source; count=$$(find "$$src" -type f -name '*.glean' | wc -l | tr -d ' '); \
	test "$$count" -gt 0; test -z "$$(find "$$src" ! -type d ! -name '*.glean' -print)"; \
	for step in 1 2 3; do \
	  env -i "$$g" --check "$$src"; \
	  env -i "$$g" --source --pack "$$src" > "$$d/$$step.gsf" 2>"$$d/packed"; \
	  grep -q "code=0 .*members=$$count .* returned" "$$d/packed" || { cat "$$d/packed" >&2; exit 1; }; \
	  env -i "$$g" --build-self aarch64-apple-darwin < "$$d/$$step.gsf" > "$$d/$$step.image"; \
	  cp "$$d/$$step.image" "$$d/$$step"; sign_image "$$d/$$step"; g="$$d/$$step"; \
	done; \
	cmp "$$d/2.gsf" "$$d/3.gsf"; cmp "$$d/2.image" "$$d/3.image"; cmp "$$d/2" "$$d/3"; \
	env -i "$$g" --check "$$src"; \
	env -i "$$g" --run standalone/checks/orbit.glean --coded > "$$d/orbit"; \
	grep -qx 'cycle: 24 instructions, seen 70b4457f68c418b3, returned' "$$d/orbit"; \
	mv "$$d/3.gsf" "$(NATIVE)/glean.gsf"; mv "$$d/3.image" "$(NATIVE)/glean.image"; \
	mv "$$g" "$(APP)"; echo "self: glean built by glean from $$count glean files, the same bytes twice"

reproduce: self
	@gzip -dc "$(IMAGE)" | cmp - "$(NATIVE)/glean.image"
	@echo "the compiler reproduced its bootstrap image"

graph: self
	@env -i "$(APP)" --graph standalone/native.json

laws: self
	@env -i "$(APP)" --laws examples

# Compare the full reply, including the final machine and port records.
# The coded mode also reports the number and size of its generated laws.
define compare_programs
	@set -eu; umask 077; export LC_ALL=C; g="$(APP)"; \
	d=$$(mktemp -d "$(NATIVE)/run.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	$(1) \
	for input in $(2); do \
	  env -i "$$g" --run "$$input" --walked > "$$d/walked"; \
	  env -i "$$g" --run "$$input" --coded > "$$d/coded"; \
	  grep -Eq '^the laws: [1-9][0-9]* .*bytes for arm64$$' "$$d/coded"; \
	  sed '/^the laws: /d' "$$d/coded" > "$$d/trace"; cmp "$$d/walked" "$$d/trace"; \
	  env -i "$$g" --compile "$$input" > "$$d/image"; \
	  chmod 700 "$$d/image"; codesign -s - --timestamp=none -i org.glean.application "$$d/image"; \
	  codesign --verify --strict "$$d/image"; \
	  (cd "$$d" && env -i ./image > native); cmp "$$d/walked" "$$d/native"; rm "$$d/image"; \
	  n=$$(grep -c ', returned$$' "$$d/native"); test "$$n" -gt 0; \
	  case "$$input" in \
	    standalone/proofs) \
	      sed -nE 's/^[[:space:]]*journey[[:space:]]+([[:alnum:]_]+).*/\1/p' "$$input"/*.glean > "$$d/declared"; \
	      sed -nE 's/^([[:alnum:]_]+): .*[,] returned$$/\1/p' "$$d/native" > "$$d/returned"; \
	      cmp "$$d/declared" "$$d/returned" ;; \
	    *joined.glean) grep -qx 'composed: 5 instructions, seen 095a01b193b6a6ef, returned' "$$d/native" ;; \
	    *held.glean) grep '^held' standalone/evidence/held--coded.out > "$$d/rows"; grep '^held' "$$d/native" | cmp - "$$d/rows" ;; \
	    *with-phase.glean) test "$$n" -eq 25; grep -q '^native_phase: .*returned$$' "$$d/native" ;; \
	  esac; echo "$$(basename "$$input") $$n journeys, walked, coded and standalone"; \
	done
endef

library: self
	@set -eu; umask 077; d=$$(mktemp -d "$(CURDIR)/$(NATIVE)/library.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	env -i "$(APP)" --library > "$$d/list"; \
	printf '%s\n' up air water qbit pbit liquidlight softpoint | cmp - "$$d/list"; \
	cd standalone/source; while read -r name; do \
	  env -i "$(APP)" --library "$$name" > "$$d/actual"; \
	  case "$$name" in \
	    up|air|water) set -- "library/$$name.glean" ;; \
	    softpoint) set -- stack/softpoint/laws/plane.glean stack/softpoint/laws/glass.glean ;; \
	    qbit) set -- stack/qbit/laws/*.glean stack/qbit/nested/*.glean ;; \
	    *) set -- "stack/$$name/laws/"*.glean ;; \
	  esac; cat "$$@" > "$$d/expected"; cmp "$$d/expected" "$$d/actual"; \
	done < "$$d/list"
	$(call compare_programs,:;,@up @air @water @pbit @qbit @liquidlight @softpoint standalone/checks/joined.glean)

stack: library

# Add the reference journeys to the programs which define their laws.
define quantum_inputs
v=standalone/checks/vectors; \
for src in law/quantum/*.glean; do \
  base=$$(basename "$$src"); cat "$$src" > "$$d/$$base"; \
  if test -f "$$v/$$base"; then cat "$$v/$$base" >> "$$d/$$base"; fi; \
done; \
test "$$(grep -h '^journey held' "$$d"/*.glean | wc -l)" -eq 416; \
cat examples/quantum.glean standalone/checks/native-phase.glean > "$$d/with-phase.glean"; \
sed '/^journey /,$$d' examples/quantum.glean > "$$d/world"; \
cat "$$d/world" "$$v/quantum.glean" > "$$d/held.glean";
endef

quantum: self
	$(call compare_programs,$(quantum_inputs),"$$d"/*.glean)

# Build the proof checker with the same native source linker as the compiler.
.PHONY: deduction-checker declarations deduction-0 deduction-5130 deduction-8599 deduction-10060
deduction-checker: self
	@set -eu; umask 077; g="$(APP)"; k=standalone/deductions/kernel; \
	d=$$(mktemp -d "$(NATIVE)/kernel.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	cat standalone/deductions/rows.glean standalone/deductions/terms.glean > "$$d/derivations.glean"; \
	env -i "$$g" --check "$$d/derivations.glean"; \
	mkdir -p "$$d/src/core" "$$d/src/entry"; \
	cp -R standalone/source/library standalone/source/stack "$$d/src/"; \
	cat "$$k/world.glean" "$$k/lanes.glean" > "$$d/src/core/00-world.glean"; \
	cp "$$k"/[0-9][0-9]-*.glean "$$d/src/core/"; cp "$$k/entry.glean" "$$d/src/entry/main.glean"; \
	env -i "$$g" --check "$$d/src"; \
	env -i "$$g" --source --pack "$$d/src" > "$$d/kernel.gsf"; \
	env -i "$$g" --build-self aarch64-apple-darwin < "$$d/kernel.gsf" > "$$d/deduce"; \
	chmod 700 "$$d/deduce"; codesign -s - --timestamp=none -i org.glean.calculus "$$d/deduce"; \
	codesign --verify --strict "$$d/deduce"; mv "$$d/deduce" "$(NATIVE)/deduce"

# The first field counts completed jobs. The second gives the last job to check.
# Each process returns a complete prefix of the requested range. make -j2
# permits two ranges to run together, with the same final declaration order.
deduction-0 deduction-5130 deduction-8599 deduction-10060: deduction-checker
	@set -eu; set -o pipefail; umask 077; g="$(CURDIR)/$(NATIVE)/deduce"; s=standalone/deductions; \
	d=$$(mktemp -d "$(NATIVE)/deductions.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	case "$@" in \
	  deduction-0) first=0; last=5130 ;; \
	  deduction-5130) first=5130; last=8599 ;; \
	  deduction-8599) first=8599; last=10060 ;; \
	  deduction-10060) first=10060; last=10718 ;; \
	esac; \
	sed -n "$$((first+1)),$$last p" "$$s/order.tsv" > "$$d/expected"; \
	cursor=$$first; : > "$$d/checked"; \
	while test "$$cursor" -lt "$$last"; do \
	  rc=0; { printf '%06d%06d' "$$cursor" "$$last" && cat "$$s/terms.glean"; } | \
	    env -i "$$g" --build-self aarch64-apple-darwin > "$$d/result" || rc=$$?; \
	  if test "$$rc" -ne 0; then \
	    echo "deduce failed at cursor $$cursor, exit $$rc" >&2; cat "$$d/result" >&2; exit "$$rc"; \
	  fi; \
	  cat "$$d/result" >> "$$d/checked"; \
	  n=$$(wc -l < "$$d/checked" | tr -d ' '); next=$$((first+n)); \
	  if test "$$next" -le "$$cursor" || test "$$next" -gt "$$last"; then \
	    echo "deduce returned an invalid job count at cursor $$cursor" >&2; exit 1; \
	  fi; \
	  head -n "$$n" "$$d/expected" | cmp - "$$d/checked" || { echo "deduce order differs at cursor $$cursor" >&2; exit 1; }; \
	  cursor=$$next; echo "deduced through $$cursor of $$last"; \
	done; \
	mv "$$d/checked" "$(NATIVE)/$@.tsv"; echo "checked jobs $$((first+1)) through $$last"

declarations: deduction-0 deduction-5130 deduction-8599 deduction-10060
	@set -eu; set -o pipefail; \
	cat "$(NATIVE)/deduction-0.tsv" "$(NATIVE)/deduction-5130.tsv" "$(NATIVE)/deduction-8599.tsv" "$(NATIVE)/deduction-10060.tsv" | cmp - standalone/deductions/order.tsv; \
	echo "912 project declarations and 916 imported theorems with dependencies, 10718 native jobs matched the declaration order"

proofs: declarations
	$(call compare_programs,:;,standalone/proofs)

code: self
	$(call compare_programs,:;,standalone/checks/orbit.glean examples/asks.glean examples/bridge examples/stage.glean)

# Each control changes one expected word. All paths must lose the same round.
.PHONY: holders
holders: quantum
	@set -eu; umask 077; d=$$(mktemp -d "$(NATIVE)/lost.XXXXXXXX"); trap 'rm -rf "$$d"' EXIT; \
	for name in index coeff product division restoring binary-division quantum; do \
	  if test "$$name" = quantum; then \
	    sed '/^journey /,$$d' examples/quantum.glean > "$$d/lost.glean"; pick=held1; \
	  else cp "law/quantum/$$name.glean" "$$d/lost.glean"; pick=held1_1; fi; \
	  cat "standalone/checks/vectors/lost/$$name.glean" >> "$$d/lost.glean"; \
	  env -i "$(APP)" --compile "$$d/lost.glean" > "$$d/$$name"; chmod 700 "$$d/$$name"; \
	  codesign -s - --timestamp=none -i org.glean.application "$$d/$$name"; codesign --verify --strict "$$d/$$name"; \
	  for mode in walked coded native; do \
	    if test "$$mode" = native; then set -- "$$d/$$name" "$$pick"; else set -- "$(APP)" --run "$$d/lost.glean" "$$pick" "--$$mode"; fi; \
	    rc=0; env -i "$$@" > "$$d/$$mode" 2> "$$d/$$mode.err" || rc=$$?; test "$$rc" = 1; \
	    grep -q "^$$pick: .* LOST$$" "$$d/$$mode"; cmp "$$d/walked.err" "$$d/$$mode.err"; \
	  done; sed '/^the laws: /d' "$$d/coded" | cmp - "$$d/walked"; cmp "$$d/native" "$$d/walked"; \
	  echo "$$name changed word detected in all three modes"; \
	done

verify: graph library holders proofs code
	@echo "native verification passed"
