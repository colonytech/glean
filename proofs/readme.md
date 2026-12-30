# native proofs

glean checks each proof body against its declared type. it also runs [companion journeys](journeys) that exercise arithmetic, induction, program execution and return. each journey checks the consequences of its stated premises.

## run the checks

run these commands from the repository root or the extracted kit on `macOS arm64`. each command builds what it needs and runs offline.

| command | scope |
| --- | --- |
| `make declarations` | check all 10,718 type and body pairs |
| `make proofs` | check the declarations and replay 824 journeys in walked, coded and standalone execution |
| `make quantum` | check the quantum laws, vectors and phase examples in all three modes |
| `make verify` | run the full suite, including the compiler, libraries, examples and proofs |

use `make -j2 declarations` to run two ranges at a time. the [build](../makefile) assembles the [row declarations](deductions/rows.glean) and [proof terms](deductions/terms.glean) and builds the [checker](deductions/kernel). the checker infers the type of each body and checks that it converts to the declared type. a theorem must state a proposition. both the statement and proof must be closed.

## coverage

a job checks one type and body at a particular choice of universe levels. a declaration can require several jobs. the [project index](deductions/declarations.tsv) covers 912 declarations. the [library index](deductions/imports.tsv) maps 3,516 theorem names to their jobs.

| material | jobs |
| --- | ---: |
| 910 project theorems and lemmas, plus two proof-bearing definitions | 941 |
| supporting project proofs and further specializations | 960 |
| library theorems | 4,533 |
| supporting definitions | 4,272 |
| witnesses for opaque interfaces | 12 |
| **total** | **10,718** |

the two definitions are `coupled_cavity_transition` and `intent_cavity_transition`. of the 960 supporting jobs, 954 cover 950 other project theorems. six check further specializations of `glean.times_add`, `glean.rung` and `glean.fib_rung`.

the [inventory](obligations.json) links each project declaration to its jobs and related journeys. the 834 distinct journey names include 824 in [the proof program](journeys), six in [the phase checks](../checks/native-phase.glean) and four in [the quantum example](../examples/quantum.glean). `make quantum` runs the latter ten as part of its suite. the 694 requests for dependency reports are recorded separately.

## trace a result

look up `glean.returns` in the project index. its declaration number is 685. in [the job order](deductions/order.tsv), row 8690 identifies symbol 729, declaration 685, type 199574 and body 206454. a zero in the declaration column marks a supporting job. for example, `And.left` is a library theorem. job 1 checks symbol 963, type 265844 and body 265847.

the [reader](deductions/kernel/70-run.glean) takes six decimal digits for the number of preceding jobs and six for the last job in the range. each invocation returns consecutive results. a range assumes that the earlier jobs have passed. the build checks each result in order and compares the four joined ranges with all 10,718 rows.

## foundations

the [foundations](deductions/kernel/20-foundations.glean) fix the closed types of three logical axiom schemes. twelve entries instantiate these schemes at the universe levels in use.

| scheme | rule |
| --- | --- |
| `propext` | propositions that imply each other are equal |
| `Classical.choice` | a proof that a type is inhabited permits selection of an element |
| `Quot.sound` | related values have equal images in the quotient |

the quotient rules form a quotient, inject a representative, lift a function that respects the relation and eliminate into propositions. applying a lift or an induction rule to an injected representative reduces to the corresponding function applied to that representative.

the [inference rules](deductions/kernel/50-rules.glean) use de Bruijn indices for bound variables. an abstraction has a dependent product type. for each application, the checker verifies the argument type and substitutes the argument into the result type. product formation uses the maximum of the domain and range levels, with an impredicative proposition sort. a local definition checks its value against its annotation before substitution. projection specializes the constructor type using the parameters and earlier fields.

conversion reduces functions, local definitions, projections, equality transport and eliminators. it uses function and record eta, proof irrelevance and [natural number computation](deductions/kernel/10-naturals.glean). the checker uses the arithmetic definitions for symbolic reduction and limits expansion of large symbolic subtractions. literal arithmetic uses up to 144 digits of 30 bits. a capacity error stops verification.

a dependency on another proof job must point to an earlier job. the 12 opaque witnesses show that the declared types have values. the checker keeps the witnesses sealed during reduction. for example, the platform witness supplies 64 and a proof of the allowed width. the behavior of external string, hashing, storage and system services remains outside the proof.

the trusted base includes the axiom schemes, the rules for sorts, inductive families, constructors, projections, recursion and quotients, the family signatures, 606 recursor equations and the implementations of the checker, compiler and execution environment. the conclusions apply to the listed declarations under these assumptions. the soundness of the checker itself requires a separate proof.

## source of the declarations

the source paths and line numbers in the inventory refer to the [original source snapshot](https://github.com/colonytech/glean/tree/9c99ad2d77593d6f011d175c9bd9a5d337f6cb0c). the translation used Lean 4.35.0 to read elaborated terms once. the native checker reads the translated terms directly. the library material retains its [notices](deductions/notice) and [license](deductions/license).

## read the terms

`row(k,x,y)` records a shared expression or an entry in the declaration tables. expressions appear after their children. the first 1,444,654 rows are expressions. the remaining 62,808 rows describe the environment and job order.

| k | expression | x | y |
| --- | --- | --- | --- |
| 1 | bound variable | de Bruijn index | 0 |
| 2 | sort | level | 0 |
| 3 | constant | symbol | 0 |
| 4 | application | function | argument |
| 5 | abstraction | domain | body |
| 6 | dependent product | domain | codomain |
| 7 | local binding | abstraction | value |
| 8 | projection | 256 times the family number plus the field index | record |
| 9 | natural number | low digit in base 2^30 | higher digits or zero |

a level stores a maximum in four six-bit fields. the low field is the constant. each further nonzero field gives an offset from one of three independent level variables. strings use `String.ofList` with Unicode character values.

the remaining rows assign value `y` at index `x`. the [input rules](deductions/kernel/70-run.glean) show each assignment. tags 20 and 21 supply types and transparent definitions. tags 22 through 34 describe families, constructors, primitive operations, recursors and built-in symbols. tags 35 through 40 supply job order, required position, body, source declaration, job count and theorem status. tags 42 through 45 specify equality recursion, constructor identity, structure fields and structure elimination.

## replay the companion journeys

the directory [proofs/journeys](journeys) is one program. after [building glean](../readme.md#build-and-run), run these commands from the repository root.

```sh
env -i .build/native/glean --check proofs/journeys
env -i .build/native/glean --run proofs/journeys --walked
env -i .build/native/glean --run proofs/journeys --coded
```

to make a reusable executable, use a fresh output path.

```sh
set -eu
umask 077
work=$(mktemp -d)
env -i .build/native/glean --compile proofs/journeys > "$work/prove"
chmod 700 "$work/prove"
codesign -s - --timestamp=none -i org.glean.proofs "$work/prove"
env -i "$work/prove"
```

the compiler checks the language rules. running the result replays the proofs. a failed inference changes a register inside `round`, so the journey reports `LOST` and the executable returns a failure status. a successful run returns status 0. signing is a packaging step on `macOS`.

## what the replay proves

the arithmetic checker in [00-linear.glean](journeys/00-linear.glean) deals with mathematical integers. a journey names up to seven independent variables in a fixed order. `row(i,r,k,x,y,z,a)` declares a constant k and the first four coefficients. `more` supplies the last three. `term` supplies a degree-two coefficient. relation 1 means the expression is nonnegative. relation 2 means it equals zero. `discharge(h,n)` reads rows 1 through h as premises and verifies every later row. the conclusions are conditional on exactly those premises.

`infer` combines earlier rows with integer multipliers. a negative multiplier requires an equation. an equation goal uses equations alone. for an inequality goal `V`, the checker verifies a weighted sum `S` of known nonnegative rows, a positive denominator q, and a constant residual `S − qV` less than q. integrality then implies `V ≥ 0`. for an equation the residual must vanish. `combine` checks multiplication of two nonnegative affine expressions, antisymmetry or multiplication of an affine equation by a free variable. the coefficient and product bound is 2^59 − 1. each residual has four terms or fewer. the symbolic input values have no machine-word bound.

[13-equations.glean](journeys/13-equations.glean) checks finite first-order derivations over arbitrary functions. earlier lines supply premises. inference rules cover equality, congruence, pairing, projections and choices. `conclude` identifies the required final terms. a pair is the only input on which a projection reduces. the last two selection rules require an explicit yes or no and an explicit pair of alternatives.

[32-polynomials.glean](journeys/32-polynomials.glean) checks an acyclic graph of constants, variables, sums, differences and products. each row includes a proposed expansion. the checker subtracts it from the expression obtained from earlier rows. a separate lane compares the two requested expressions. a proof succeeds when every coefficient difference is zero. thirteen variables occupy four bits each in the monomial key. a witness stores up to 32 terms, with exponent at most seven per variable and coefficient magnitude at most 2^24. these bounds keep the intermediate products and sums exact. the variables stand for arbitrary mathematical integers.

the arithmetic and equality journeys carry their declarations in .glean calls. comments spell out the formulas for review. each check uses the numeric declarations. changing a formula in a comment has no effect. the trusted code is the checker, its invocation, the meaning assigned to the declarations and the executing compiler. the source is executable code. replay checks the stated consequences. verifying a translation from another specification requires its own argument.

### return and observation

[14-nesting.glean](journeys/14-nesting.glean) through [21-conditions.glean](journeys/21-conditions.glean) cover the two recursive halves, read stability, exchange, execution in both orders and the local conditions for return. for example, the second step of a sequence requires a fitted state at the join. `returns_seq_and_rounds` checks that the first child supplies that fit. `returns_seq` uses the child inverses at their actual entry states.

[22-structure.glean](journeys/22-structure.glean) and [23-blocks.glean](journeys/23-blocks.glean) separate the two cases of restoring a register after a question. inside the braid's read and write set, the answer preserves every value the inverse can read. outside that set the forward and reverse steps both leave the register alone. the braid leaves the answer register outside its read and write set. `question_kept` checks why the value observed there survives the inverse.

[24-rungs.glean](journeys/24-rungs.glean) through [29-omission.glean](journeys/29-omission.glean) cover repeated action, paths, constructor reversal, residue intervals, selections and omitted steps. the field check uses a distinct symbolic slot for each parameter. the direction and action fields range over all their possible values.

[30-amplitudes.glean](journeys/30-amplitudes.glean) compares coefficients of formal products in the basis 1, w, w², w³. each ordered tuple of indices names a monomial. [31-matrices.glean](journeys/31-matrices.glean) checks equations on matrices and vectors under the stated premises, including exact division where needed. the files for source audit and device interfaces use the same arithmetic and equality rules together with finite checks for their alphabets and layouts.

[40-signed.glean](journeys/40-signed.glean) selects a signed sum or difference for every legal combination of signs, order and empty inputs. [41-words.glean](journeys/41-words.glean) checks the two wrap decisions separately and proves that both cannot occur on the same word. the scan identities treat 2^64 as a symbolic radix. [42-magnitude.glean](journeys/42-magnitude.glean) checks the index, tile and extent bounds. [43-coefficients.glean](journeys/43-coefficients.glean) states the required normalization and division premises. [44-boundary.glean](journeys/44-boundary.glean) runs the two-word carry through a third word and checks reduction with a factor of 2^129.

[46-grammar.glean](journeys/46-grammar.glean) checks the projection of two- and three-position tokens and how a rewrite moves through a larger word. [47-observations.glean](journeys/47-observations.glean) and [48-projection.glean](journeys/48-projection.glean) check phase ordering, the preservation of observations and the equations for a projected step.

[50-induction.glean](journeys/50-induction.glean) checks how a proof at one date or list length gives a proof at the next. [51-induction-cases.glean](journeys/51-induction-cases.glean) supplies twelve derivations. each specifies an equation on arbitrary terms. the checker substitutes zero and a successor, or an empty list and a head followed by a tail. it checks the base before it admits the induction hypothesis. every other equation must follow from the definitions, the stated observation premises or the rules in [13-equations.glean](journeys/13-equations.glean).

`induction_times_add` proves the composition of two sequences of steps. `induction_sight` and `induction_sight_reads` derive the projection and readout for every date from the respective one-step premises. `induction_runs_append` and `induction_sounds_append` instantiate the hypothesis at the state after the head statement. `induction_packet_no_loss` checks both the empty and occupied list at a positive count.

`induction_run_all`, `induction_sound_all` and `induction_ok_all` connect a block to its list of statements. `induction_back_all` starts with an arbitrary list after the reversed block. it moves the inverse of the head to the front of that list and applies the induction hypothesis to the tail. the empty list gives the reverse of the block alone.

`induction_join_split` and `induction_split_join` check both directions of the qbit coordinate change. at depth zero the address has one value. at the next depth its leading bit selects one of two restrictions. the checker instantiates the hypothesis independently at the low child and the high child.

the definitions for these twelve journey checks appear in `induction_definition`. the typed jobs check each original induction with its own hypotheses, substitutions and conclusion.

### quantum observations

combine the 19 journeys in [quantum.glean](../examples/quantum.glean) with the six [phase checks](../checks/native-phase.glean). run the following commands after `make reproduce`. all 25 journeys should return.

```sh
set -eu
umask 077
work=$(mktemp -d)
cat examples/quantum.glean checks/native-phase.glean > "$work/quantum.glean"
env -i .build/native/glean --check "$work/quantum.glean"
env -i .build/native/glean --run "$work/quantum.glean" --coded
```

| journey | check |
| --- | --- |
| `native_phase` | eight addresses at each of five observations |
| `native_split_entry` | a single matrix entry and two additions to the same entry give the same amplitudes and weight |
| `native_wide_site` | both words of site 2^64 + 2 and every output amplitude |
| `native_plus_record` | system and record after a copy and its inverse |
| `native_rotation_certificate` | both orders of multiplication by the adjoint |
| `native_ring_ease` | cancellation and both exact divisions by the square root of two |

for the proof behind `native_split_entry`, look up `Glean.Quantum.given_adds`, `Glean.Quantum.unitary_split_entry` and `Glean.Quantum.unitary_sparse_returned` in the [project index](deductions/declarations.tsv). their jobs are 7,954, 7,959 and 7,960 respectively.
