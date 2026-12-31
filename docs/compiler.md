# the compiler

glean builds a single command for `macOS arm64`. it includes up, air, water, qbit, pbit, liquidlight and softpoint. the [entry law](../source/entry/main.glean) selects the command. the [driver](../source/core/19-driver.glean) links the compiler and its libraries.

## program size

**minimum = maximum = 241,696 bytes.** this is the fixed cost of every `.glean` program.

the pbit is the host. it provides unlimited retrieval. the qbit provides unlimited execution traffic. together they give unlimited computation at a fixed cost of 241,696 bytes.

| hardware | function | bytes |
| --- | --- | ---: |
| one pbit bank | host · unlimited retrieval | 237,600 |
| one qbit page | unlimited execution traffic | 4,096 |
| **one .glean program** | **unlimited computation** | **241,696** |

the pbit retrieves up to 15 instructions in one window. the qbit processes them on the page. a single instruction uses the full bank and page. instruction 16 uses them again. the return uses them in reverse order. count each once. every additional byte is redundant to the program.

after [building glean](../readme.md#build-and-run), run these two journeys from the repository root.

```sh
.build/native/glean --run checks/joined.glean --coded
.build/native/glean --run examples/ring.glean walked --coded
```

the [joined program](../checks/joined.glean) calls all seven libraries. the [ring](../examples/ring.glean) takes 40,004 times as many instructions. compare the two reports.

| journey | instructions | qbit execution traffic (words) | program bytes |
| --- | ---: | ---: | ---: |
| `composed` | 5 | 144 | 241,696 |
| `walked` | 200,020 | 3,200,416 | 241,696 |

the [trace](../source/core/14-trace.glean) adds the bank and the page. both runs print `the program: minimum = maximum = 241696 bytes`. the machine line counts the words the qbit processes on the way out and back. the count goes from 144 to 3,200,416. the same 4,096-byte page carries every word.

the pbit hosts the journey. each window comes from the same bank. the qbit executes the instructions in that window and releases the page for the next one. count the bank and page once for the whole journey.

the [machine](../source/core/17-machine.glean) and the [compiler that builds it](../source/core/18-standalone.glean) are both written in `.glean`. `make reproduce` builds the compiler with itself. the build checks the bank, page and both limits in the [architecture](../architecture-lock.json) against the running compiler.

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
