# native proofs

glean checks all 912 project declarations, the 916 library theorems previously supplied by signature, and the dependencies they use. Every theorem in the [symbol table](deductions/symbols.tsv) has a checked proof body. The [foundations](deductions/kernel/20-foundations.glean) specify the three logical axiom schemes and the quotient primitives.

## check the complete proof set

Run `make declarations` from the repository root or the extracted native kit on macOS arm64. Use `make -j2 declarations` for two workers. Run `make proofs` to include the 824 companion journeys in walked, coded and standalone execution. Run `make verify` to include the compiler, all seven libraries and examples.

The [native build](../makefile) starts with the bootstrap image. It builds glean from 52 source files. glean checks the [row declaration](deductions/rows.glean) together with the [proof terms](deductions/terms.glean), then compiles the [checker](deductions/kernel). The checker reads the terms and infers the type of each body. It checks that the inferred type converts to the declared type. A theorem must state a proposition. Both its statement and its proof must be closed.

The check runs offline. It uses the native glean compiler and macOS tools for file assembly, code signing, scheduling and result comparison. The [inventory](obligations.json) records source paths at [the original revision](https://github.com/colonytech/glean/tree/9c99ad2d77593d6f011d175c9bd9a5d337f6cb0c).

## coverage

| Checked material | Jobs |
| --- | ---: |
| 910 project theorems and lemmas plus two proof-bearing definitions | 941 |
| 950 supporting project theorems | 960 |
| 916 earlier library theorems | 1,436 |
| 2,600 additional library theorems | 3,097 |
| Supporting definitions | 4,272 |
| Witnesses for opaque interfaces | 12 |
| **Total** | **10,718** |

The two project definitions are `coupled_cavity_transition` and `intent_cavity_transition`. The [project inventory](obligations.json) links source positions, jobs and execution journeys. The 694 requests to print dependencies are recorded separately.

The [library index](deductions/imports.tsv) gives the earlier uses, general cases and complete job list for each theorem. The 916 names had 955 distinct signatures in the previous build. The checker covers 1,247 general cases. A universe parameter is either zero or an arbitrary positive level. Each positive level keeps a symbolic variable. The general cases and previous uses overlap in 875 jobs. Other proofs require 109 further specializations. Each additional dependency is checked at every level combination used by the proof set.

## trace a result

Find `And.left` in the library index. Job 1 checks symbol 963. Its type starts at expression 265844 and its proof at 265847. Find `glean.returns` in the [project index](deductions/declarations.tsv). Declaration 685 comes from [line 590 of the original declaration](https://github.com/colonytech/glean/blob/9c99ad2d77593d6f011d175c9bd9a5d337f6cb0c/src/glean/step.lean#L590). Job 8690 checks symbol 729. Its type starts at 199574 and its body at 206454. The type is a dependent product. The body is an abstraction over the same domain, expression 108887.

Each row in [order.tsv](deductions/order.tsv) gives the job, symbol, project declaration, type and body. Zero in the third field indicates a supporting job. The [reader](deductions/kernel/70-run.glean) receives six decimal digits for the number of preceding jobs, then six for the final job in the interval. Each invocation returns a consecutive series of complete results. The build checks every result against its expected position and compares the four joined intervals with the complete order. A single interval assumes its predecessors. Acceptance requires all four intervals from 1 through 10718.

## foundations

The native calculus has three logical axiom schemes. The checker fixes their closed types, including their binders, universe levels and constant references. Twelve concrete axiom entries implement these schemes at the levels in use.

| Scheme | Rule |
| --- | --- |
| `propext` | If propositions imply each other, they are equal. |
| `Classical.choice` | A proof that a type is inhabited permits selection of an element. |
| `Quot.sound` | If a relation holds between two values, their images in its quotient are equal. |

The quotient rules form a quotient, inject a representative, lift a function that respects the relation and eliminate into propositions. Applying a lift or an induction rule to an injected representative reduces to the associated function applied to that representative.

The [inference rules](deductions/kernel/50-rules.glean) use de Bruijn indices for bound variables. An abstraction has a dependent product type. For each application, the checker verifies the argument type and substitutes the argument into the result type. Product formation uses the maximum of the domain and range levels, with an impredicative proposition sort. A local definition checks its value against its annotation before substitution. Projection specializes the constructor type using the parameters and earlier fields.

Conversion reduces functions, local definitions, projections, equality transport and eliminators. It uses function and record eta, proof irrelevance and [natural number computation](deductions/kernel/10-naturals.glean). The checker uses the checked arithmetic definitions for symbolic reduction and limits expansion of large symbolic subtractions. Literal arithmetic uses up to 144 digits of 30 bits. An arithmetic capacity error stops verification.

A theorem or definition can refer only to an earlier checked job. Twelve opaque interfaces have checked witnesses that their declared types are inhabited. The checker keeps the witnesses sealed during reduction. For example, the identity witness maps a proof of a proposition to itself. The platform witness supplies 64 and a proof of the allowed width. The witnesses make no assertion about the behavior of external string, hashing, storage or system services.

The trusted base includes these logical schemes, the rules for sorts, inductive families, constructors, projections, recursion and quotients, the supplied family signatures and 606 recursor equations, and the implementations of the checker, compiler and execution environment. The checker uses the family declarations and their computation rules as primitives. The verification result covers the listed declarations under these foundations. A soundness proof for the checker itself would require a separate argument.

## source and correspondence

The one-time migration read elaborated terms from Lean 4.35.0 and the original project at `9c99ad2`. It translated the theorem bodies and definitions to glean and retained the [source notices](deductions/notice) and [license](deductions/license). The comparison with `71d959e` preserved all 1,901 earlier type and body pairs. The independent source comparison and the native proof check answer separate questions. The comparison checks the translation. The native run establishes each deduction from the stated foundations.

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

the directory `proofs/journeys` is one .glean program. set `G` to the absolute path of the native compiler. run these commands from the repository root on `macOS arm64`.

```sh
G="$PWD/.build/native/glean"
env -i "$G" --check proofs/journeys
env -i "$G" --run proofs/journeys --walked
env -i "$G" --run proofs/journeys --coded
```

to make a reusable executable, use a fresh output path.

```sh
work=$(mktemp -d)
env -i "$G" --compile proofs/journeys > "$work/prove"
chmod 700 "$work/prove"
codesign -s - --timestamp=none "$work/prove"
env -i "$work/prove"
```

the compiler checks the language rules. running the result replays the proofs. a failed inference changes a register inside `round`, so the journey reports `LOST` and the executable returns a failure status. a successful run returns status 0. signing is a packaging step on `macOS`.

## what the replay proves

the arithmetic checker in `00-linear.glean` deals with mathematical integers. a journey names up to seven independent variables in a fixed order. `row(i,r,k,x,y,z,a)` declares a constant k and the first four coefficients. `more` supplies the last three. `term` supplies a degree-two coefficient. relation 1 means the expression is nonnegative. relation 2 means it equals zero. `discharge(h,n)` reads rows 1 through h as premises and verifies every later row. the conclusions are conditional on exactly those premises.

`infer` combines earlier rows with integer multipliers. a negative multiplier requires an equation. an equation goal uses equations alone. for an inequality goal `V`, the checker verifies a weighted sum `S` of known nonnegative rows, a positive denominator q, and a constant residual `S − qV` less than q. integrality then implies `V ≥ 0`. for an equation the residual must vanish. `combine` checks multiplication of two nonnegative affine expressions, antisymmetry or multiplication of an affine equation by a free variable. the coefficient and product bound is 2^59 − 1. each residual has four terms or fewer. the symbolic input values have no machine-word bound.

`13-equations.glean` checks finite first-order derivations over arbitrary functions. earlier lines supply premises. inference rules cover equality, congruence, pairing, projections and choices. `conclude` identifies the required final terms. a pair is the only input on which a projection reduces. the last two selection rules require an explicit yes or no and an explicit pair of alternatives.

`32-polynomials.glean` checks an acyclic graph of constants, variables, sums, differences and products. each row includes a proposed expansion. the checker subtracts it from the expression obtained from earlier rows. a separate lane compares the two requested expressions. a proof succeeds when every coefficient difference is zero. thirteen variables occupy four bits each in the monomial key. a witness stores up to 32 terms, with exponent at most seven per variable and coefficient magnitude at most 2^24. these bounds keep the intermediate products and sums exact. the variables stand for arbitrary mathematical integers.

the arithmetic and equality journeys carry their declarations in .glean calls. comments spell out the formulas for review. each check uses the numeric declarations. changing a formula in a comment has no effect. the trusted code is the checker, its invocation, the meaning assigned to the declarations and the executing compiler. the source is executable code. replay checks the stated consequences. verifying a translation from another specification requires its own argument.

### return and observation

`14-nesting.glean` through `21-conditions.glean` cover the two recursive halves, read stability, exchange, execution in both orders and the local conditions for return. for example, the second step of a sequence requires a fitted state at the join. `returns_seq_and_rounds` checks that the first child supplies that fit. `returns_seq` uses the child inverses at their actual entry states.

`22-structure.glean` and `23-blocks.glean` separate the two cases of restoring a register after a question. inside the braid's read and write set, the answer preserves every value the inverse can read. outside that set the forward and reverse steps both leave the register alone. the braid leaves the answer register outside its read and write set. `question_kept` checks why the value observed there survives the inverse.

`24-rungs.glean` through `29-omission.glean` cover repeated action, paths, constructor reversal, residue intervals, selections and omitted steps. the field check uses a distinct symbolic slot for each parameter. the direction and action fields range over all their possible values.

`30-amplitudes.glean` compares coefficients of formal products in the basis 1, w, w², w³. each ordered tuple of indices names a monomial. `31-matrices.glean` checks equations on matrices and vectors under the stated premises, including exact division where needed. the files for source audit and device interfaces use the same arithmetic and equality rules together with finite checks for their alphabets and layouts.

`40-signed.glean` selects a signed sum or difference for every legal combination of signs, order and empty inputs. `41-words.glean` checks the two wrap decisions separately and proves that both cannot occur on the same word. the scan identities treat 2^64 as a symbolic radix. `42-magnitude.glean` checks the index, tile and extent bounds. `43-coefficients.glean` states the required normalization and division premises. `44-boundary.glean` runs the two-word carry through a third word and checks reduction with a factor of 2^129.

`46-grammar.glean` checks the projection of two- and three-position tokens and how a rewrite moves through a larger word. `47-observations.glean` and `48-projection.glean` check phase ordering, the preservation of observations and the equations for a projected step.

`50-induction.glean` checks how a proof at one date or list length gives a proof at the next. `51-induction-cases.glean` supplies twelve derivations. each specifies an equation on arbitrary terms. the checker substitutes zero and a successor, or an empty list and a head followed by a tail. it checks the base before it admits the induction hypothesis. every other equation must follow from the definitions, the stated observation premises or the rules in `13-equations.glean`.

`induction_times_add` proves the composition of two sequences of steps. `induction_sight` and `induction_sight_reads` derive the projection and readout for every date from the respective one-step premises. `induction_runs_append` and `induction_sounds_append` instantiate the hypothesis at the state after the head statement. `induction_packet_no_loss` checks both the empty and occupied list at a positive count.

`induction_run_all`, `induction_sound_all` and `induction_ok_all` connect a block to its list of statements. `induction_back_all` starts with an arbitrary list after the reversed block. it moves the inverse of the head to the front of that list and applies the induction hypothesis to the tail. the empty list gives the reverse of the block alone.

`induction_join_split` and `induction_split_join` check both directions of the qbit coordinate change. at depth zero the address has one value. at the next depth its leading bit selects one of two restrictions. the checker instantiates the hypothesis independently at the low child and the high child.

the definitions for these twelve journey checks appear in `induction_definition`. the typed jobs check each original induction with its own hypotheses, substitutions and conclusion.

### quantum observations

the six companion journeys use the actual laws of `examples/quantum.glean`. join that program and `checks/native-phase.glean` in a fresh directory and check the result. both original and added journeys run together.

```sh
work=$(mktemp -d)
cat examples/quantum.glean checks/native-phase.glean > "$work/quantum.glean"
env -i "$G" --check "$work/quantum.glean"
env -i "$G" --run "$work/quantum.glean" --coded
```

`native_phase` checks eight addresses at each of five observations. `native_split_entry` compares a single matrix entry with two additions to the same entry. it checks all amplitudes and the weight. jobs 296 and 297 check the original statements about entry splitting and exact return of the sparse list. `native_wide_site` reads both words of site 2^64 + 2 and every output amplitude. `native_plus_record` compares the system and record after a copy and its inverse. `native_rotation_certificate` checks the two orders of multiplication by the adjoint. `native_ring_ease` checks cancellation and both exact divisions by the square root of two.
