# the compiler

glean builds a single command for `macOS arm64`. it includes up, air, water, qbit, pbit, liquidlight and softpoint. the [entry law](../source/entry/main.glean) selects the command. the [driver](../source/core/19-driver.glean) links the compiler and its libraries.

## program size

every `.glean` program has the same minimum and maximum size. count the bank once and the page once.

| hardware | function | bytes |
| --- | --- | ---: |
| one pbit bank | unlimited retrieval | 237,600 |
| one qbit page | unlimited processing | 4,096 |
| **one .glean program** | **out and back** | **241,696** |

the pbit retrieves a window of up to 15 instructions. the qbit processes them on the page. instruction 16 begins a new window on the same page. on the way back the machine takes the instructions in reverse order. a second bank or page would be redundant.

the [machine](../source/core/17-machine.glean) and the [compiler that writes it into an executable](../source/core/18-standalone.glean) are both `.glean` programs. `make reproduce` runs that compiler on its own source. the resulting compiler builds itself again.

after [building glean](../readme.md#build-and-run), run these two journeys from the repository root.

```sh
.build/native/glean --run checks/joined.glean --coded
.build/native/glean --run examples/ring.glean walked --coded
```

the [joined program](../checks/joined.glean) calls all seven libraries in 5 instructions. the [ring](../examples/ring.glean) takes 200,020. read the last line of each run. the word count tells you how much passed through. the bank and page tell you the program size.

the source file holds the spelling of the program. the native image holds the code for a processor. the host supplies memory for the state a journey visits. each has its own byte count. the [program size](../architecture-lock.json) counts the pbit and qbit once, however many times the journey uses them.

## run a journey

run the examples from the repository root after [building glean](../readme.md#build-and-run).

```sh
.build/native/glean --check examples/one.glean
.build/native/glean --run examples/one.glean figured --walked
.build/native/glean --run examples/one.glean figured --coded
```

`--walked` interprets the steps. `--coded` runs the generated machine code. compare the trace on the `figured` line. coded execution also reports the number of laws and their size.

## compile an application

this example builds and signs a standalone program in a new directory. it checks the signature and runs the `phase` journey with an empty environment.

```sh
set -eu
umask 077
work=$(mktemp -d)
.build/native/glean --compile examples/quantum.glean > "$work/quantum"
chmod 700 "$work/quantum"
codesign -s - --timestamp=none -i org.glean.quantum "$work/quantum"
codesign --verify --strict "$work/quantum"
env -i "$work/quantum" phase
```

the trace for `phase` is `eb8f1704a196dfdc`. supply journey names to select them in declaration order. omit the names to run them all. a failed round reports `LOST` and exits with a failure status. the device options are `--light`, `--sound` and `--touch`.

## inspect a program

use `.build/native/glean --help` for arguments and `--library` for the built-in libraries.

| command | result |
| --- | --- |
| `--check` | checks the source. success is silent. a source refusal exits with status 15. |
| `--seal` | describes each world |
| `--law` | lists checked steps and their inverses |
| `--said` | lists worlds, laws and journeys |
| `--ir` | writes [token records](records.md) |
| `--compile`, `--whole` | write an unsigned executable image |
| `--code` | reports image details and optionally writes the image |
| `--source --pack` | packs a source tree for the compiler |
| `--batch`, `--json` | report decisions on source files |
| `--compile-batch` | writes one image per input in a new directory |
| `--session` | checks revisions with undo and redo |
| `--server`, `--worker` | serve full-document edits over the language server protocol |

## rebuild the compiler

`make self` expands the [bootstrap image](../bootstrap/glean-macos-arm64.gz) and signs it locally. each of three passes checks, packs and builds the 52 source files. the first pass lets a change to the [emitter](../source/core/10-arm64.glean) take effect. the last two passes must agree on the packed source, unsigned image and signed command.

the [build](../makefile) checks the source again and runs [orbit](../checks/orbit.glean) before it installs the command in `.build/native`. `make reproduce` also compares the unsigned image with the bootstrap. to start from another compiler, use `make self SEED=/absolute/path/to/glean`.

to reproduce one pass by hand after `make self`, run these commands from the repository root.

```sh
set -eu
umask 077
work=$(mktemp -d)
g="$PWD/.build/native/glean"
env -i "$g" --source --pack source > "$work/source.gsf"
env -i "$g" --build-self aarch64-apple-darwin < "$work/source.gsf" > "$work/image"
cmp .build/native/glean.image "$work/image"
cp "$work/image" "$work/glean"
chmod 700 "$work/glean"
codesign -s - --timestamp=none -i org.glean.bootstrap "$work/glean"
codesign --verify --strict "$work/glean"
cmp "$g" "$work/glean"
env -i "$work/glean" --check source
```

## verification

`make verify` runs the [verification graph](../checks/graph.json), compares the library exports with their source files and runs the [proof checks](../proofs/readme.md). it checks both single files and directories of source files.

`make holders` runs the [quantum checks](../checks/quantum) against [independent vectors](../checks/vectors) for 102 gates and 416 multiword answers. seven controls each change an expected word. walked, coded and standalone execution must all detect the change.

[program grammar](grammar.md) · [source contract](../architecture-lock.json) · [license](../license) · [notice](../notice)
