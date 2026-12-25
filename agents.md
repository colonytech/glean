# glean

start with the laws of return and nesting in `src/glean/step.lean` and `src/glean/protocol.lean`. a nested program declares its cursor with `world name nested where`. a register with one address and no extent is of the nest: the cursor reaches it through `src/glean/nest.h` and does not hold it. keep `glean.cursor_bound`, the compiler and the emitted c assertion in agreement. check the accepted and refused worlds with `make laws`. report the size of the cursor separately from the state it selects. follow [qbit](https://git.colony.technology/qbit) for a complete execution.

read the model in `proofs/lean/model.lean` and the contract in `architecture-lock.json`. change the model first. compile the functions in that model into the executable. keep the cursor and the proof snapshots in the same process. preserve the original toolchain's kernel checks, error messages, command line and file formats.

a law is written forward in `glean.speak` and nowhere else. never write a way back by hand. change the language in `src/glean/step.lean` first, where `returns` has to stand for it, and only then in `src/glean/speak.lean`. say why a law is refused in words its author can act on, and keep an example of it in `examples/refused.lean`. an instrument's world is closed: nothing of it is written outside glean. cross a date on its rungs and move what an observer keeps. never write that a node of a graph is done: `tools/graph.py` works it out.

run `make verify` from a clean checkout. compare diagnostics with the pinned compiler for each version of the same document. measure a fresh invocation, a batch, an edit and a return to a checked branch separately. publish the raw timings and identify the baseline for each number. state the result where the reader first needs it. keep every hypothesis that changes the result. link the source of each measurement.

keep the two marks identical in geometry. preserve the canonical clone address and route. use `scribed gate` before publication. check the self-hosted repository and each mirror from a public clone.
