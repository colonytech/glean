# verification on the m6

## native compiler

the [bootstrap record](build/images.log) starts from `029ad81`. the last three unsigned images and the [independent origin](build/pinned.log) agree. all [43 source omissions](build/omissions.log) gave status 15 and zero bytes. the [ablation result](build/ablation.json) compared a complete build with one missing `18-safety.glean`.

the [source audit](build/audit.log) counts 43 native glean files. the [lock](../architecture-lock.json) records the required modules, entry points and writes. the [gate patch](build/audit.patch) preserves the changes to the installed and canonical gate. the audit checks dependencies and required writes. the omission, mutation and execution tests check behavior.

| run | result | evidence |
| --- | --- | --- |
| static checks | 317 acceptances and 436 refusals agree with the reference kernel | [instructions](../checks/decisions.md) and [decisions](build/decisions.log) |
| native replay | 36 cases with 126 journeys including 62 in the seven libraries, plus nine rejection cases | [runs](native/results.json) and [decoding](native/rechecked.json) |
| storage and branches | 17 stress cases, including a 438,206,488-byte executable and a source larger than 64 mib | [runs](build/stress.log) and [large program](build/large.log) |
| previously unseen programs | five cases including changed code in an unused law, a changed live calculation, a lost return and new input across 48 frames | [runs](native/unseen.json) and [decoding](native/unseen-rechecked.json) |
| additional programs | 16 cases with 58 journeys checked against the parent and three extensions checked against walked execution | [runs](native/supplemental.json) |
| instruction changes | removing one forward or reverse call stopped the program. removing both reproduced the edited source. changing an operator branch reproduced subtraction | [calls](native/reachability.json) and [operator](build/operator.log) |
| selection | the requested journey matched the parent. an unknown name failed | [selector](native/selector.json) |
| syntax | 35 malformed inputs gave status 15 and zero bytes. three legal variants compiled | [controls](build/grammar.log) |
| recursion and computed repeats | native, walked and the independent seed agreed on all 24 instructions | [orbit](build/orbit.log) |

the replay launched signed copies in fresh directories without source or compiler access. it compared traces, diagnostics, exit status and device files. the independent decoder checked 282,872 rows, 3,878 block pairs and 20,246 statement links in the main set. the held-out set added 1,486 rows, 63 pairs and 111 links. these counts include repeated use of one program with different inputs.

## grammar and proof

the [native certificate](grammar/native.log) passed all 16 journeys. the [walked](grammar/walked.log) and [coded](grammar/coded.log) traces agreed after excluding the coded size report. all [42 altered runs](grammar/negative.log) failed their rounds. the [source checks](../checks/records.md) cover the complete compiler core, the certificate itself and deliberate field edits. [reproduction](../checks/regular.md) gives the transition counts and commands.

lean 4.35.0 checked [188 theorems](build/kernel.log) in 11 files with warnings as errors. [the axiom report](build/proof.log) contains only the standard axioms allowed by the project. [independent replay](build/replay.log) checked 3,319 declarations. the [proofs](../proof) import the canonical cavity core. they cover storage, branch distances, reversible updates, exact literal comparisons, the audit and the boundary between regular languages and nesting. their assumptions include correctly identified spans and lawful helpers. these proofs cover the modeled operations. they do not establish universal equivalence with the reference kernel or end-to-end processor correctness.

to repeat the kernel check, use the toolchain `leanprover/lean4:v4.35.0`. start in `standalone` in the repository or inside the extracted package.

```sh
set -eu
umask 077
export LEAN_PATH=$(mktemp -d)
(
  if test -d support; then cd support; else cd ../proofs/lean; fi
  lean -DwarningAsError=true -o "$LEAN_PATH/jolt_spec.olean" jolt_spec.lean
  lean -DwarningAsError=true -o "$LEAN_PATH/cavity_core.olean" cavity_core.lean
)
for file in proof/*.lean
do
  lean -DwarningAsError=true "$file"
done
```

## historical records for 27804f1

the measurements below belong to the previous 32-file compiler. its native self-build and its two runtime modes supplied the starting point for this work.

the reference was glean 0.14.0 at effe42f on arm64 macos. the active compiler tree and the installed reference had separate roles. all paths here are relative to this folder.

| check | observation | record |
| --- | --- | --- |
| independent origin | the reference ran the reversible adapter and produced the same 1,753,112 bytes | [seed](next-seed.log) |
| self-build | the signed command packed the sources. its successor built the same unsigned image in a clean folder with an empty environment | [cold run](cold.log) |
| compiler input | the tab rule edit changed a rebuilt compiler. restoring the source recovered every byte. all 20 core omissions and five other malformed builds produced zero bytes | [audit](audit.json) |
| seven libraries | 62 journeys in each mode, two joined inputs, seven edits that changed execution and all 12 missing library sources refused | [replay](final32.log) and [edits](library/influence.json) |
| malformed sources | 13 broken library inputs refused. clean source and a trailing comment passed | [controls](library/faults.json) |
| regular operations | nine certificate journeys per mode. 90,816 scanner cases, 4,864 automaton transitions and 3,328 reader comparisons. 13 altered witnesses detected in both modes | [walked](cert--walked.log) and [coded](cert--coded.log), [alterations](alterations.log) |
| nested syntax | zero, one and twelve matched pairs returned the same value. eleven or thirteen closers for twelve openers failed | [cursor](nesting.json) |
| hosted programs | 19 programs matched in both modes, 38 comparisons | [examples](examples/results.json) |
| quantum calculation | 102 independent gates in 16 journeys. sites up to 256 bits and amplitudes up to three words. altering one word caused a lost return in both modes | [holder](holder.log) |
| device transfers | four programs per mode with matching input and output files, including the liquidlight and softpoint laws | [devices](devices.json) and [refusals](refused.log) |

the comparisons keep journey names, counts, traces, machine totals and diagnostics. the coded summary reports the shared runtime size. the reference reports its own per-law code size. that one line is excluded from trace equality.

the previous compiler tree included reference journeys and validation models that the generated command skipped. those files remain in the development project. the standalone build has its own source tree. the public release, editor, board targets, full refusal corpus and other operating systems have separate acceptance work.

[ring](examples/ring.json) returned the same 200,020-instruction trace in both modes. in the concurrent replay on the m6, coded execution took 220.94 seconds against 10.45 for the reference. walked execution took 218.94 seconds against 23.04. these are observed times under load.
