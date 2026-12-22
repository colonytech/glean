<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/mark-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/mark.svg">
  <img alt="glean" src="assets/mark.svg" width="112">
</picture>

# glean

you change a line in a proof, check it, then put it back exactly the way it was. why should you have to prove the same thing twice?

glean is a lean 4.35.0 toolchain. it keeps the checked document in [softspace](https://git.colony.technology/softspace). each branch has its own source, proof state and diagnostics. [the mark](docs/primitive.md) traces two continuations of one proof. you can go back to the point where the proof held, take another direction and come back to the error exactly where you left it.

we tested this on [Moment.lean](https://github.com/lmtlssss/math/blob/3b8cac6b7252ddb232c6e5cdee0a153fdfe6fc2e/mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean/Moment.lean) from the [abilitesophi paper](https://research.aquariuslab.org/hyper-organization-via-bijective-abilitesophi/). we put an example above the first declaration and alternated between a true statement and a false one. both editors returned the same diagnostics on all 21 versions, including the error ranges. we timed six returns to a checked version on an apple m1. the median time to diagnostics fell from **484.27 ms to 41.45 ms**. [read the individual timings](receipts/editor.json).

what if you never go back to a proof? we put `import Lean` at the top of eight independent files. if you start lean separately for each file you load the same environment eight times. `glean --batch` loads it once. each file still has its own namespace.

then we changed one theorem eleven times. we gave lean the whole file each time and sent the edits to one `glean --session` process. both accepted the same eight versions and rejected the same four. each row gives the median time for the whole job over five runs on an apple m6.

| [command line](receipts/cli.json) | lean | glean | lean / glean |
| --- | ---: | ---: | ---: |
| one file | 597.632 ms | 623.318 ms | 0.96× |
| eight independent files | 4972.177 ms | 651.498 ms | 7.63× |
| twelve revisions | 1740.541 ms | 166.140 ms | 10.48× |

what about the files another proof imports? we asked each compiler to write eight small modules to disk. each source starts with `import Lean`. over four runs on the m6, eight calls to `lean -o` took a median of 3329.362 ms. one call to `glean --compile-batch` took 446.943 ms, a **7.45×** speedup. lean imported every object after each run.

then we took four proofs out of the paper. Bias and Noise start from the same imports. Double and Switch share a different set. we kept the other 73 modules in place. lean loaded the imports four times. glean loaded each set once. the median over four runs fell from **6273.122 ms to 3320.234 ms** (1.89×). after every run lean gave the same axiom report for all 883 declarations, byte for byte. [compilation results](receipts/compile.json).

we rebuilt all 77 modules of the [paper](https://github.com/lmtlssss/math/tree/3b8cac6b7252ddb232c6e5cdee0a153fdfe6fc2e/mathematics/discrete-mathematics/hyper-organization-via-bijective-abilitesophi/lean) from source. in this earlier test with glean 0.1.0, both compilers started a fresh process for each module. lean took 69.76 s and 71.38 s. glean took 76.73 s and 73.84 s. all four builds produced the same axiom report for 883 declarations. [module times and build order](receipts/abilitesophi.json).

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
"$g" --batch proofs/lean/policy.lean proofs/lean/jolt_spec.lean
printf '%s\n' '{"op":"check","text":"example : 1 = 1 := rfl"}' \
  '{"op":"edit","start":14,"stop":15,"text":"2"}' \
  '{"op":"undo"}' '{"op":"redo","revision":2}' | "$g" --session Trial.lean
```

the four answers are true, false, true and false. each answer includes the revision, its parent and the messages for that source.

run `make bench` to repeat the command line comparison. for the paper, run `bash check.sh` in the paper’s lean directory to prepare the dependencies. from the glean checkout, run `python3 tools/paper.py /path/to/abilitesophi/lean`. the [build script](tools/paper.py) uses an empty output directory for each run. run `python3 tools/subset.py /path/to/abilitesophi/lean` to build the reference once and time the four replacements.

## where the work goes

**editor.** run `glean --server` through a lean editor. the worker retains eight completed versions per document. exact text selects a finished version. a new edit starts from the closest source by common prefix. lean decides which commands and tactics it can reuse. import changes follow the editor's worker restart protocol. `GLEAN_TRACE=1` prints exact returns on stderr. the standard worker handles special runtime and plugin flags.

**session.** `--session File.lean` reads one json object per line. `read` loads the file, `check` takes a complete `text`, and `edit` replaces the half-open interval from `start` to `stop` with `text`. offsets count unicode scalar values from zero. `undo` selects the parent. `redo` takes a direct child by revision number. revisions start at one. the process retains all branches until it exits. restart after rebuilding dependencies or changing external inputs used by metaprograms.

**batch.** `--batch` checks independent source files in order. matching headers share the imported environment. each file gets its own module name and private namespace. build dependencies first. the command returns one if any file fails.

**compile.** build the dependencies of A and B first. from the module root, run `lean +glean --compile-batch objects A.lean B.lean`. the command creates a new directory called `objects`. A and B must be independent. each distinct header runs in a separate process. on success, another proof can import `objects/A.olean` and `objects/B.olean`. if Together.lean imports both, run `LEAN_PATH="objects${LEAN_PATH:+:$LEAN_PATH}" lean Together.lean`.

**compiler.** the executable links the lean kernel, elaborator and compiler directly. the ordinary command line, code generation and lake build use the lean 4.35.0 libraries. the speedup comes from work retained across checks.

## proof state

the four words of the [pass h carrier](proofs/lean/model.lean) select a frame and record source bytes, errors and messages in a session. xor takes the address from one frame to another. the inverse restores the previous address, counters and generation together. [restore_exact](src/history.lean) proves the editor returns the requested text. the proof trees occupy memory in proportion to the retained state. the carrier itself occupies 16 bytes.
