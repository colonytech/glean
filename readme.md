<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/mark.svg">
  <img alt="glean" src="docs/mark.svg" width="112">
</picture>

# glean

compile arbitrary, boundless, classically-distinguishable quantum programs at a fixed boundary cost natively in .glean

write a law once. glean builds both directions. a single program can use up, air, water, qbit, pbit, liquidlight and softpoint in the same world.

## run the compiler

[download glean for macOS arm64](https://git.colony.technology/colonytech/glean/releases/download/native-33ca522/glean-native-macos-arm64-33ca522.tar.gz). extract the archive and open the `glean-native` directory in Terminal.

```sh
./glean --run checks/joined.glean --coded
```

the [joined program](checks/joined.glean) calls all seven libraries. look for `composed: 5 instructions, seen 095a01b193b6a6ef, returned`.

## build and run

to build from [source](source) on macOS arm64, use `make`, `codesign` and the [bootstrap image](bootstrap/glean-macos-arm64.gz) in the repository. after cloning, you can build and verify offline.

```sh
git clone https://git.colony.technology/glean.git
cd glean
make reproduce
.build/native/glean --run checks/joined.glean --coded
```

`make reproduce` builds glean from its 52 `.glean` files and compares the result with the bootstrap image.

## read a program

a world declares the registers. a law changes them. a journey calls the laws and checks the result. in [one.glean](examples/one.glean), `figure()` changes 67 to 1. `back figure()` restores 67. in [quantum.glean](examples/quantum.glean), the `phase` journey checks the amplitudes of a quantum state.

## verify and package

`make verify` runs the compiler, library and example checks. it also checks [10,718 type and body pairs](proofs/readme.md#coverage) and replays 824 proof journeys in three execution modes.

`make kit` writes `.build/native/glean-native.tar.gz`. extract it, enter `glean-native` and run `./glean --help`.

[compiler](docs/compiler.md) · [grammar](docs/grammar.md) · [examples](examples) · [proofs](proofs/readme.md)
