# glean

glean compiles its 52 source files into a single `macOS arm64` command. the [driver](source/core/19-driver.glean) checks the source, emits the instructions and writes the executable. the command includes up, air, water, qbit, pbit, liquidlight and softpoint. the compiler and the programs it makes run with an empty environment.

## build the compiler

from the repository root, run the following commands on an arm64 mac.

```sh
make reproduce
g="$PWD/.build/native/glean"
env -i "$g" --check standalone/source
env -i "$g" --library
env -i "$g" --run standalone/checks/joined.glean --coded
```

the [joined program](checks/joined.glean) calls all seven libraries. the journey `composed` returns the trace `095a01b193b6a6ef`. the command prints the executable law count and the final machine report separately.

`make self` starts with the [compressed native image](bootstrap/glean-macos-arm64.gz). the [build recipe](native.mk) expands and signs it locally. each compiler checks, packs and builds the sources. three passes let a changed emitter take effect before the final two builds are compared. the packed input, unsigned images and signed commands must agree. the new compiler checks the source again and runs [orbit](checks/orbit.glean) before installation in `.build/native`. `make reproduce` also compares the result with the bootstrap image.

to build a source change with an existing compiler, run `make self SEED=/absolute/path/to/glean`. the seed runs as a program. the new image is assembled from the [sources](source) with the [arm64 emitter](source/core/10-arm64.glean) and [image writer](source/core/09-image.glean). the build uses the system tools for file operations, signing and comparison. all compilation runs in glean.

## compile an application

```sh
set -eu
umask 077
g="$PWD/.build/native/glean"
work=$(mktemp -d)
env -i "$g" --compile standalone/checks/joined.glean > "$work/joined"
chmod 700 "$work/joined"
codesign -s - --timestamp=none -i org.glean.joined "$work/joined"
codesign --verify --strict "$work/joined"
(cd "$work" && env -i ./joined composed)
```

each executable contains its laws and journeys. supply journey names to select them in declaration order. omit the names to run them all. a failed round reports `LOST` and returns a failure status. for device input and output, use `--light`, `--sound` and `--touch`.

for a quantum program, run `env -i "$g" --run examples/quantum.glean phase crossed --coded`. replace the input to `--compile` above with `examples/quantum.glean` and run the resulting command with the same journey names. the traces must agree.

## inspect a program

| command | output |
| --- | --- |
| `--check` | a silent success or a refusal with status 15 |
| `--seal` | a description of each world |
| `--law` | checked steps and inverses |
| `--said` | worlds, laws and journeys |
| `--ir` | [token records](checks/records.md) |
| `--compile`, `--whole` | an unsigned executable image |
| `--code` | image details and an optional output file |
| `--source --pack` | a source frame for the compiler |
| `--json`, `--batch` | decisions on source files |
| `--compile-batch` | one image per input in a fresh directory |
| `--session` | checked revisions with undo and redo |
| `--server`, `--worker` | full-document language server requests |

use `--help` for arguments. the native commands accept glean source. the [reference toolchain](../readme.md#reference-toolchain) retains the previous interfaces for `C` output and `Lean` documents.

## rebuild the compiler

run the following commands from the repository root after `make self`. the only compiler here is the executable just built.

```sh
set -eu
umask 077
work=$(mktemp -d)
g="$PWD/.build/native/glean"
env -i "$g" --source --pack standalone/source > "$work/source.gsf"
env -i "$g" --build-self aarch64-apple-darwin < "$work/source.gsf" > "$work/image"
cmp .build/native/glean.image "$work/image"
cp "$work/image" "$work/glean"
chmod 700 "$work/glean"
codesign -s - --timestamp=none -i org.glean.bootstrap "$work/glean"
codesign --verify --strict "$work/glean"
cmp "$g" "$work/glean"
env -i "$work/glean" --check standalone/source
```

## verify the result

`make verify` runs the [native graph](native.json), compares each library export with the source files and compares the walked, coded and standalone results. `make holders` replays the [independent vectors](checks/vectors) for 102 gates and 416 multiword answers. a separate set of seven controls checks that changing an expected word loses the round in each mode.

`make declarations` runs 10,718 native checks for the [912 project declarations](deductions/declarations.tsv), [3,516 library theorems](deductions/imports.tsv) and their dependencies. the [foundations](proofs.md#foundations) give the logical axioms, inference rules and trusted inputs. `make proofs` also runs the [824 companion journeys](proofs) and compares their names in declaration order. the [proof guide](proofs.md) explains the checker, terms and assumptions. [the checkpoint](checkpoint.md) records the executable sizes and the independent build through the reversible ports. [the grammar](checks/grammar.md) describes the language accepted by the application compiler.

[license](license) · [notice](notice)
