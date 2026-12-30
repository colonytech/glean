<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/mark.svg">
  <img alt="glean" src="docs/mark.svg" width="112">
</picture>

# glean

compile arbitrary, boundless, classically-distinguishable quantum programs at a fixed boundary cost natively in .glean

**241,696 bytes.** the minimum and maximum size of every `.glean` program. every byte beyond 241,696 is redundant.

the pbit gives unlimited retrieval through one 237,600-byte bank. the qbit gives unlimited processing through one 4,096-byte page. the sixteenth instruction goes through the same bank and page as the first. so does the last, and every instruction on the way back.

glean is an [unrestricted grammar](docs/grammar.md). the [machine](source/core/17-machine.glean) is written in `.glean`. so is the [compiler](source/entry/main.glean) that builds it. the software defines the hardware that runs the software.

[run 5 and 200,020 instructions on the same machine](docs/compiler.md#program-size).

## run the compiler

[download glean for macOS arm64](https://git.colony.technology/colonytech/glean/releases/download/native-33ca522/glean). in Terminal, open the download directory and run

```sh
chmod +x ./glean
./glean --version
```

## build and run

to build from [source](source) on macOS arm64, use `make`, `codesign` and the [bootstrap image](bootstrap/glean-macos-arm64.gz) in the repository. after cloning, you can build and verify offline.

```sh
git clone https://git.colony.technology/glean.git
cd glean
make reproduce
.build/native/glean --run checks/joined.glean --coded
```

`make reproduce` builds glean from its 52 `.glean` files and compares the result with the bootstrap image.

the [joined program](checks/joined.glean) calls all seven libraries. look for `composed: 5 instructions, seen 095a01b193b6a6ef, returned`.

## read a program

a world declares the registers. write a law once. glean builds both directions. a journey calls the laws and checks the result. in [one.glean](examples/one.glean), `figure()` changes 67 to 1. `back figure()` restores 67. in [quantum.glean](examples/quantum.glean), the `phase` journey checks the amplitudes of a quantum state.

## verify

`make verify` runs the compiler, library and example checks. it also checks [10,718 type and body pairs](proofs/readme.md#coverage) and replays 824 proof journeys in three execution modes.

[compiler](docs/compiler.md) · [grammar](docs/grammar.md) · [examples](examples) · [proofs](proofs/readme.md)
