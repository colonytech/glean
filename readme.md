<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/mark.svg">
  <img alt="glean" src="docs/mark.svg" width="112">
</picture>

# glean

**241,696 bytes.** the minimum and the maximum size of every `.glean` program.

the pbit is the host. it provides unlimited retrieval. the qbit provides unlimited execution traffic. together they give unlimited computation at a fixed cost of 241,696 bytes.

**fixed cost with no upper bound on the work.** one pbit bank of 237,600 bytes and one qbit page of 4,096 bytes serve the first instruction, the last and every step back. every byte beyond 241,696 is redundant to the program.

glean is an [unrestricted grammar](docs/grammar.md). the [machine](source/core/17-machine.glean) is written in `.glean`. so is the [compiler](source/entry/main.glean) that builds it. the software defines the hardware that runs the software.

compile arbitrary, boundless, classically-distinguishable quantum programs at a fixed boundary cost natively in .glean

[run 5 and 200,020 instructions at the same fixed cost](docs/compiler.md#program-size) · [ietf draft -08](https://datatracker.ietf.org/doc/draft-lmtlssss-glean/08/)

## run the compiler

[download glean for macos arm64](https://git.colony.technology/glean/releases/download/latest/glean). open the download directory in your terminal and list the built-in libraries.

```sh
chmod +x ./glean
./glean --library
```

## build and run

to build from [source](source) on macos arm64, use `make`, `codesign` and the [bootstrap image](bootstrap/glean-macos-arm64.gz) in the repository. after cloning, you can build and verify offline.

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
