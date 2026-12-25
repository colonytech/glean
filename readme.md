<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/mark.svg">
  <img alt="glean" src="assets/mark.svg" width="112">
</picture>

# glean

**we write a reversible law once. glean proves the return and compiles both directions to c.**

we use the same language for a classical register and a quantum program. [a law with its inverse acts as a gate](src/glean/protocol.lean) on nested coordinates at every finite depth. we can compose these gates, read the result at any address and run the complete program backward.

in [qbit](https://github.com/colonytech/qbit) we use that law to run reversible quantum circuits on classical silicon. [pbit](https://github.com/colonytech/pbit) carries the instructions. the state nests in softerspace. the boundary stays fixed.

## declare the boundary

`world cursor nested where` puts the boundary in the language. the compiler checks the shape of each field, proves the cursor fits and prints its size in the seal. the [qbit program](https://github.com/colonytech/qbit/blob/main/nested/circuit.lean) uses nine words at every depth. the [language rule](docs/law.md#nested-worlds) applies to every nested world.

[revertere harmonia](https://zenodo.org/records/25614284) gives the theory. the [internet-draft](https://datatracker.ietf.org/doc/html/draft-lmtlssss-glean) specifies the language foundation. the [program theorem and execution record](https://github.com/colonytech/qbit/blob/main/docs/recognition.md) connect the proof to a run on silicon.

glean is also a lean 4.35.0 toolchain in [softspace](https://git.colony.technology/softspace). check a proof, rewind an edit and continue from either branch.

## write a law

```lean
law date of fall "fall *w, int64_t t" {
  with pushes() {                                                     -- what pushes each grain, from where all of them are
    each i < 4096 {
      each c < 3 { v[i,c] += push(i,c) }
      once met[i] when lies(i) { turn v[i,2]  trade v[i,2] by 5, heat[i,2] by 1 }
      when met[i] >= 0 && t - met[i] < 160 { each c < 3 { trade v[i,c] by 8, heat[i,c] by 7 } }
    }
  }
  each i < 4096 { each c < 3 { x[i,c] += v[i,c] } }
}
```

4,096 grains fall on a slope, strike, slide and lie still. nothing here says how they get up again, and they do, to the last bit: friction does not round a pace away, it trades digits with the heat. glean checks the form of the law at compile time. the [return theorem](docs/law.md#what-is-left-to-the-run) states the conditions on the values. we check those conditions in the running program.

```sh
glean --law examples/fall.lean > fall.inc
```

the whole law of [smoke](https://smoke.aquariuslab.org), 65,024 parcels in two films and the ash that breaks from the rod, is written this way in [two files](https://git.colony.technology/aquariuslab/demos). the c they print stands on the digest of the hand-written law they replaced, at the same speed. over 1,200 dates out and back the theorem asks 17,312,400 things of the numbers, and none of them is wrong. [the language](docs/law.md).

## one boundary, any depth, any date

a world may be closed: every register, every fn and every law of it is written in glean, and its seal says so. on qbit's proof that any state nests and returns at every depth stand three theorems for every law there will be. worlds nest, and a law in each of them is a gate with its inverse. a date that acts as a rotor is crossed on its rungs, one for every one the date is written with. an observer moves only what he keeps.

```lean
law crosses(n) of ring { rungs j of n { do turns  do looks } }
```

a ring of 16,576 bytes is at date 10^18 in 24 rungs, and back to the byte. what is done of the language is worked out from the files as they stand and written nowhere: [the graph](docs/graph.md).

a wire may be lent: it is nothing before it is borrowed and nothing after. a borrowing that is a braid, a reading and the braid's way back is strung. glean sees that in its form and holds the proof that the wire is nothing again, so the run is asked nothing of it.

```lean
law reads() of braid { each k < 4096 { borrow t[1] { do brings  said[k] ^= t[0]  undo brings } } }
```

## come back to a proof

glean keeps the checked document in memory. each branch has its own source, proof state and diagnostics. [the mark](docs/primitive.md) traces two continuations of one proof. you can go back to the point where the proof held, take another direction and come back to the error exactly where you left it.

## run

start with elan, lean 4.35.0, python 3.9 or later, make and a c compiler. the build uses the pinned toolchain's compiler libraries and editor source.

```sh
git clone https://git.colony.technology/glean.git
cd glean
make verify
python3 tools/install.py
lean +glean --glean-version
```

the installer adds a toolchain named `glean`. keep lean 4.35.0 installed alongside it. run `lake +glean build` in a lean 4.35.0 project. use `elan override set glean` in that project to select it for your editor. reload the project. `elan override unset` returns selection to the project's toolchain file.

the build also works directly from the checkout.

```sh
g="$PWD/.build/toolchain/bin/glean"
"$g" --law examples/wave.lean
"$g" --batch proofs/lean/policy.lean proofs/lean/jolt_spec.lean
printf '%s\n' '{"op":"check","text":"example : 1 = 1 := rfl"}' \
  '{"op":"edit","start":14,"stop":15,"text":"2"}' \
  '{"op":"undo"}' '{"op":"edit","start":14,"stop":15,"text":"(1)"}' \
  '{"op":"undo"}' '{"op":"redo","revision":2}' \
  '{"op":"undo"}' '{"op":"redo","revision":3}' | "$g" --session Trial.lean
```

revision 1 passes. revision 2 fails. undo, then make revision 3 from the original proof. it passes. both branches report revision 1 as their parent. replay revision 2 to recover its diagnostic and revision 3 to recover the passing proof.

## measured behavior

we tested this on [Moment.lean](https://github.com/lmtlssss/math/blob/3b8cac6b7252ddb232c6e5cdee0a153fdfe6fc2e/mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean/Moment.lean) from the [abilitesophi paper](https://research.aquariuslab.org/hyper-organization-via-bijective-abilitesophi/). we put an example above the first declaration and alternated between a true statement and a false one. both editors returned the same diagnostics on all 21 versions, including the error ranges. we timed six returns to a checked version on an apple m1. the median time to diagnostics fell from **484.27 ms to 41.45 ms**. [read the individual timings](receipts/editor.json).

`glean --batch` loads one environment for a batch of files. we put `import Lean` at the top of eight independent files. starting lean separately for each file loads the same environment eight times. each file in the batch keeps its own namespace.

then we changed one theorem eleven times. we gave lean the whole file each time and sent the edits to one `glean --session` process. both accepted the same eight versions and rejected the same four. each row gives the median wall time for the whole job over five runs on an apple m6 with lean 4.35.0. the one-file row starts a fresh process for each tool. the batch and revision rows compare fresh lean processes with one glean process that retains the environment.

| [command line](receipts/cli.json) | lean | glean | lean / glean |
| --- | ---: | ---: | ---: |
| one file | 597.632 ms | 623.318 ms | 0.96× |
| eight independent files | 4972.177 ms | 651.498 ms | 7.63× |
| twelve revisions | 1740.541 ms | 166.140 ms | 10.48× |

what about the files another proof imports? we asked each compiler to write eight small modules to disk. each source starts with `import Lean`. over four runs on the m6, eight calls to `lean -o` took a median of 3329.362 ms. one call to `glean --compile-batch` took 446.943 ms, a **7.45×** speedup. lean imported every object after each run.

then we took four proofs out of the paper. Bias and Noise start from the same imports. Double and Switch share a different set. we kept the other 73 modules in place. lean loaded the imports four times. glean loaded each set once. the median over four runs fell from **6273.122 ms to 3320.234 ms** (1.89×). after every run lean gave the same axiom report for all 883 declarations, byte for byte. [compilation results](receipts/compile.json).

we rebuilt all 77 modules of the [paper](https://github.com/lmtlssss/math/tree/3b8cac6b7252ddb232c6e5cdee0a153fdfe6fc2e/mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean) from source. in this earlier test with glean 0.1.0, both compilers started a fresh process for each module. lean took 69.76 s and 71.38 s. glean took 76.73 s and 73.84 s. all four builds produced the same axiom report for 883 declarations. [module times and build order](receipts/abilitesophi.json).

run `make bench` to repeat the command line comparison. for the paper, run `bash check.sh` in the paper’s lean directory to prepare the dependencies. from the glean checkout, run `python3 tools/paper.py /path/to/abilitesophi/lean`. the [build script](tools/paper.py) uses an empty output directory for each run. run `python3 tools/subset.py /path/to/abilitesophi/lean` to build the reference once and time the four replacements.

## where the work goes

**law.** `--law File.lean` checks a law and prints it as c, out and back. the language is two modules in the toolchain's own library, [`glean.step`](src/glean/step.lean) and [`glean.speak`](src/glean/speak.lean). `python3 tools/law.py folder` takes every law in a folder through the eight phases of [leanonme](https://git.colony.technology/leanonme) in their order.

**editor.** run `glean --server` through a lean editor. the worker retains eight completed versions per document. exact text selects a finished version. a new edit starts from the closest source by common prefix. lean decides which commands and tactics it can reuse. import changes follow the editor's worker restart protocol. `GLEAN_TRACE=1` prints exact returns on stderr. the standard worker handles special runtime and plugin flags.

**session.** `--session File.lean` reads one json object per line. `read` loads the file, `check` takes a complete `text`, and `edit` replaces the half-open interval from `start` to `stop` with `text`. offsets count unicode scalar values from zero. `undo` selects the parent. `redo` takes a direct child by revision number. revisions start at one. the process retains all branches until it exits. restart after rebuilding dependencies or changing external inputs used by metaprograms.

**batch.** `--batch` checks independent source files in order. matching headers share the imported environment. each file gets its own module name and private namespace. build dependencies first. the command returns one if any file fails.

**compile.** build the dependencies of A and B first. from the module root, run `lean +glean --compile-batch objects A.lean B.lean`. the command creates a new directory called `objects`. A and B must be independent. each distinct header runs in a separate process. on success, another proof can import `objects/A.olean` and `objects/B.olean`. if Together.lean imports both, run `LEAN_PATH="objects${LEAN_PATH:+:$LEAN_PATH}" lean Together.lean`.

**compiler.** the executable links the lean kernel, elaborator and compiler directly. the ordinary command line, code generation and lake build use the lean 4.35.0 libraries. the speedup comes from work retained across checks.

## proof state

the four words of the [pass h carrier](proofs/lean/model.lean) select a frame and record source bytes, errors and messages in a session. xor takes the address from one frame to another. the inverse restores the previous address, counters and generation together. [restore_exact](src/history.lean) proves the editor returns the requested text. the proof trees occupy memory in proportion to the retained state. the carrier itself occupies 16 bytes.
