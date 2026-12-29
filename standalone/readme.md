# glean

`bin/glean` compiles a file, source directory or embedded library into a standalone arm64 executable for macos. the [53 source files](source) contain 40 compiler modules, 12 library files and one table of arm64 instructions and data. glean packs these files, compiles its core and links the table into a `Mach-O` executable. the operating system provides the loader, system library and signing tool.

the [arm64 package for the mac](https://git.colony.technology/glean/releases/download/binary-08659d8/glean-macos-arm64-08659d8.zip) contains these sources and three locally signed commands. see `install.md` in the archive for the optional `Lean 4.35.0` setup. from a repository checkout, run `make self` at the root to build `.build/native/glean`. the commands below use the extracted package.

## what runs in the binary

`--seal` describes the world. `--said` prints the checked laws and journeys. `--law` and `--whole` emit `C`. `--code` gives the machine listing. `--source` writes the product to standard output and a `GSD1` transfer record to standard error. `--graph` reads a graph and computes each result from its evidence. `--laws` calls the compiler and compares each journey with three builds of the emitted `C`. install the command line tools and link `Lean` to run the full suite, including diagnostic checks.

the [target table](source/binary/arm64.glean) holds 43,904 words. it includes the compiled graph reader, source transport, law engine, code generator and proof interface. the [translation kit](https://git.colony.technology/glean/releases/download/binary-08659d8/glean-target-arm64.zip) regenerates the table from the repository's `C` and `Lean` build products. the [linker](source/core/18-target.glean) checks the row format and relocates the suffix after the compiler code. a self-build reads the table directly.

`--check`, `--compile`, native journeys and the self-build work with an empty environment. `--json`, `--batch`, `--compile-batch`, `--session`, `--worker` and `.lean` input use the `Lean` runtime. the archive includes the checked modules. to enable those commands, run `bin/link-lean` with the path to a stock `Lean 4.35.0` installation.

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

walked mode visits the steps of the law. coded mode emits machine instructions for the law. compare the journey name, instruction count, trace and return in both runs. `--compile` emits distinct forward and reverse instruction sequences for each block and branches for expression sites. the program carries its own native helpers, resolved token records, links and journey names. [the grammar and lowering notes](checks/grammar.md) describe the supported programs and limits.

run `bin/unrestricted` to check the type 0 productions. the [grammar record](evidence/binary/unrestricted.out) gives the trace and the altered rules.

[the certificate](checks/regular.md) checks seven regular languages and compares the scanner and reader with their specifications. [the record checks](checks/records.md) also compare token fields to source. unbounded nested expressions and nested comments require matching storage. the [proof](proof/model.lean) shows why no finite automaton can recognize the full unbounded source language.

to check glean itself, run `env -i bin/glean --check source` from the extracted folder. exit status 0 means the check passed. the rebuild below checks the same sources with the new compiler.

## rebuild the compiler

```sh
set -eu
umask 077
work=$(mktemp -d)
env -i bin/glean --check source
env -i bin/glean --source --pack source > "$work/source.gsf"
env -i bin/glean --build-self aarch64-apple-darwin < "$work/source.gsf" > "$work/a"
cp "$work/a" "$work/glean"
chmod 700 "$work/glean"
codesign -s - --timestamp=none -i org.glean.bootstrap "$work/glean"
codesign --verify --strict "$work/glean"
cmp bin/glean "$work/glean"
env -i "$work/glean" --check source
env -i "$work/glean" --source --pack source > "$work/again.gsf"
cmp "$work/source.gsf" "$work/again.gsf"
env -i "$work/glean" --build-self aarch64-apple-darwin < "$work/again.gsf" > "$work/b"
cmp "$work/a" "$work/b"
env -i "$work/glean" --compile checks/orbit.glean > "$work/application"
```

compare the unsigned images across systems. the [checkpoint](checkpoint.md) gives the image sizes and the [port adapter](bootstrap/emit.glean) for the independent build. [verification records](evidence/readme.md) cover execution, refusal, code changes, source omissions and the proof boundaries.

the [license](license) and [notice](notice) retain the upstream attribution.
