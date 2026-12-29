# reference binary · 29 december 2026

the [previous checkpoint](https://github.com/colonytech/glean/blob/9c99ad2/standalone/checkpoint.md) identifies the image and all 53 source files. see [the native checkpoint](../checkpoint.md) for the 52-file compiler. the [translation run](binary/translation.log) reproduced both source modules, the instruction table and the entry offsets.

| check | observation | record |
| --- | --- | --- |
| native execution | 19 programs returned, 183 checks passed | [laws](binary/laws.log) |
| machine code | 70 checks passed | [walked and coded](binary/code.log) |
| seven libraries | `095a01b193b6a6ef` returned | [joined](binary/joined.log) |
| quantum execution | 102 gates from 16 holders | [amplitudes](binary/quantum.log) |
| multiword arithmetic | 416 answers | [limbs](binary/limbs.log) |
| library and quantum suites | 6 and 63 checks passed | [library](binary/library-laws.log) and [quantum](binary/quantum-laws.log) |
| static decisions | 321 accepted, 432 refused | [replay](../checks/decisions.md) |
| refusal | 77 checks passed | [hardening](binary/hardening.log) |
| compiler input | 53 omitted files and two altered fields each gave status 15 and zero output bytes | [omissions](binary/omissions.log) |
| records | 437,992 core rows and 14,276 certificate rows | [comparison](binary/measure.log) |
| editor | 21 matching diagnostics | [times](binary/editor.log) |
| proof reader | 194 axiom reports across 11 files | [reports](binary/all-proofs.log) |
| package | identical self-builds and a complete source round trip | [build](binary/bootstrap.log) and [images](binary/images.log) |

the [release checks](https://git.colony.technology/glean/releases/download/binary-08659d8/glean-checks-08659d8.zip) include the command comparisons and the release graph. the [reader](../checks/regular.md) and [grammar](../checks/grammar.md) have separate instructions for checking the return and a deliberate fault.

## read a return

run `bin/glean --run checks/joined.glean --walked` from the extracted package. run the same journey with `--coded`. read the line that starts with `composed` in each run. the five instructions must give the same trace and both lines must end in `returned`.

the [quantum run](binary/quantum.log) compares every word of every amplitude after each gate. change one word by one and the round fails. the machine reports the same loss when it walks the law and when it executes the generated instructions. the [record check](../checks/records.md) gives the commands to read the compiler's own rows.
