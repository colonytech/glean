<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/mark.svg">
  <img alt="glean" src="docs/mark.svg" width="112">
</picture>

# one reversible law language for classical and quantum computation

write a law once in glean. the compiler checks the way back and builds both directions. one program can use up, air, water, pbit, qbit, liquidlight and softpoint in the same world.

## build and run

on `macOS arm64`, glean builds itself offline from [52 source files](source) and a [bootstrap image](bootstrap/glean-macos-arm64.gz).

```sh
git clone https://git.colony.technology/glean.git
cd glean
make reproduce
.build/native/glean --run checks/joined.glean --coded
```

[the joined program](checks/joined.glean) calls all seven libraries. the journey `composed` returns `095a01b193b6a6ef`.

## verify

`make verify` runs the compiler, libraries and examples through the [verification graph](checks/graph.json). the [proof checker](proofs/readme.md) checks 10,718 type and body pairs. glean replays 824 journeys in walked, coded and standalone execution.

`make kit` writes the compiler and its sources to `.build/native/glean-native.tar.gz`. extract the archive and run `./glean --help` inside `glean-native`.

[examples](examples) · [grammar](docs/grammar.md) · [compiler](docs/compiler.md) · [foundations](proofs/readme.md#foundations)
