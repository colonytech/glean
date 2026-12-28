# glean

`bin/glean` compiles a file, source directory or embedded library into a standalone arm64 executable for macos. all 43 implementation files under [source](source) are written in glean. the compiler emits the machine instructions and mach-o image itself. the system loader, system library and local signing tools come from macos.

the [arm64 package for the mac](https://git.colony.technology/glean/releases/download/native-a644561/glean-macos-arm64-a644561.zip) contains these sources and three signed commands. from a repository checkout, run `make self` at the root to build `.build/native/glean`. the commands below use the extracted package.

## compile and run

start in this directory. the compiler writes the unsigned image to standard output. keep its diagnostics on standard error and check the exit status before signing.

```sh
set -eu
umask 077
work=$(mktemp -d)
env -i bin/glean --compile checks/orbit.glean > "$work/orbit"
chmod 700 "$work/orbit"
codesign -s - --timestamp=none -i org.glean.orbit "$work/orbit"
codesign --verify --strict "$work/orbit"
env -i "$work/orbit" cycle
```

[orbit](checks/orbit.glean) calls mutually recursive functions, remaps a part, uses local bindings and repeats a law with a computed count. expect `cycle: 24 instructions, seen 70b4457f68c418b3, returned`. the executable needs neither the source nor the compiler. omit the journey name to run every journey.

try `--compile checks/joined.glean` to use up, air, water, pbit, qbit, liquidlight and softpoint together. its journey is `composed` and its trace is `095a01b193b6a6ef`. use `--compile @qbit` to build one library's journeys or `--library qbit` to read its source.

the generated program accepts `--touch input`, `--light film` and `--sound tape`. the input supplies planes. choose new output paths in existing directories. an interrupted write may leave an incomplete file. a failed round or return gives a nonzero exit. a compilation refusal gives status 15 and an empty output stream.

## check a program

`bin/glean --check checks/orbit.glean` checks declarations and reversible effects without executing a journey. a single path also works. success is silent. a refused program returns status 15. a library of laws can pass this check without declaring any journeys.

`--compile` and both run modes also require executable bindings and concrete storage. for example, the reference accepts an unbound variable in an expression at the static stage. execution needs a value for that variable. [the comparison](checks/decisions.md) explains which decisions the tests cover.

## check the result

```sh
bin/glean --run checks/orbit.glean --walked
bin/glean --run checks/orbit.glean --coded
bin/glean --ir checks/orbit.glean > "$work/orbit.ir"
bin/certify
```

walked mode visits source statements. coded mode caches a handler address for each statement. `--compile` emits distinct forward and reverse instruction sequences for each block and branches for expression sites. the program carries its own native helpers, resolved token records, links and journey names. [the grammar and lowering notes](checks/grammar.md) describe the supported programs and limits.

run `bin/unrestricted` to check the type 0 productions. the [grammar record](evidence/grammar/unrestricted.log) gives the trace and the altered rules.

[the certificate](checks/regular.md) checks seven regular languages and compares the scanner and reader with their specifications. [the record checks](checks/records.md) also compare token fields to source. unbounded nested expressions and nested comments require matching storage. the [proof](proof/model.lean) shows why no finite automaton can recognize the full unbounded source language.

## rebuild the compiler

```sh
set -eu
umask 077
work=$(mktemp -d)
env -i bin/glean --source --pack source > "$work/source.gsf"
env -i bin/glean --build-self aarch64-apple-darwin < "$work/source.gsf" > "$work/a"
cp "$work/a" "$work/glean"
chmod 700 "$work/glean"
codesign -s - --timestamp=none -i org.glean.bootstrap "$work/glean"
codesign --verify --strict "$work/glean"
cmp bin/glean "$work/glean"
env -i "$work/glean" --source --pack source > "$work/again.gsf"
cmp "$work/source.gsf" "$work/again.gsf"
env -i "$work/glean" --build-self aarch64-apple-darwin < "$work/again.gsf" > "$work/b"
cmp "$work/a" "$work/b"
env -i "$work/glean" --compile checks/orbit.glean > "$work/application"
```

compare the unsigned images across systems. the [checkpoint](checkpoint.md) records the bootstrap from `029ad81` and the independent build using [the port adapter](bootstrap/emit.glean). [verification records](evidence/readme.md) cover execution, refusal, code changes, source omissions and the proof boundaries.

the [license](license) and [notice](notice) retain the upstream attribution.
