# native proof replay

the directory `standalone/proofs` is one .glean program. set `G` to the absolute path of the native compiler. run these commands from the repository root on `macOS arm64`.

```sh
env -i "$G" --check standalone/proofs
env -i "$G" --run standalone/proofs --walked
env -i "$G" --run standalone/proofs --coded
```

to make a reusable executable, use a fresh output path.

```sh
env -i "$G" --compile standalone/proofs > prove
chmod 700 prove
codesign -s - --timestamp=none prove
env -i ./prove
```

the compiler checks the language rules. running the result replays the proofs. a failed inference changes a register inside `round`, so the journey reports `LOST` and the executable returns a failure status. a successful run returns status 0. signing is a packaging step on `macOS`.

## what the replay proves

the arithmetic checker in `00-linear.glean` deals with mathematical integers. a journey names up to seven independent variables in a fixed order. `row(i,r,k,x,y,z,a)` declares a constant k and the first four coefficients. `more` supplies the last three. `term` supplies a degree-two coefficient. relation 1 means the expression is nonnegative. relation 2 means it equals zero. `discharge(h,n)` reads rows 1 through h as premises and verifies every later row. the conclusions are conditional on exactly those premises.

`infer` combines earlier rows with integer multipliers. a negative multiplier requires an equation. an equation goal uses equations alone. for an inequality goal `V`, the checker verifies a weighted sum `S` of known nonnegative rows, a positive denominator q, and a constant residual `S − qV` less than q. integrality then implies `V ≥ 0`. for an equation the residual must vanish. `combine` checks multiplication of two nonnegative affine expressions, antisymmetry or multiplication of an affine equation by a free variable. the coefficient and product bound is 2^59 − 1. each residual has four terms or fewer. the symbolic input values have no machine-word bound.

`13-equations.glean` checks finite first-order derivations over arbitrary functions. earlier lines supply premises. inference rules cover equality, congruence, pairing, projections and choices. `conclude` identifies the required final terms. a pair is the only input on which a projection reduces. the last two selection rules require an explicit yes or no and an explicit pair of alternatives.

`32-polynomials.glean` checks an acyclic graph of constants, variables, sums, differences and products. each row includes a proposed expansion. the checker subtracts it from the expression obtained from earlier rows. a separate lane compares the two requested expressions. a proof succeeds when every coefficient difference is zero. thirteen variables occupy four bits each in the monomial key. a witness stores up to 32 terms, with exponent at most seven per variable and coefficient magnitude at most 2^24. these bounds keep the intermediate products and sums exact. the variables stand for arbitrary mathematical integers.

the arithmetic and equality journeys carry their declarations in .glean calls. comments spell out the formulas for review. each check uses the numeric declarations. changing a formula in a comment has no effect. the trusted code is the checker, its invocation, the meaning assigned to the declarations and the executing compiler. the source is executable code. replay checks the stated consequences. verifying a translation from another specification requires its own argument.

## how to read the proof record

`obligations.json` identifies each declaration by revision, source file, line, kind and name. the last two fields give the coverage and the journey names. the report list identifies the original requests to inspect dependencies. counts refer to source declarations. a single declaration may have several journeys, and a single journey may serve several declarations. a link records where a check runs. only a review of the statement, premises and inference rules can establish its scope.

| coverage | evidence |
| --- | --- |
| `arithmetic` | an integer sequent or coefficient identity after expansion of the definitions |
| `finite-native` | the finite statement evaluated on the native quantum laws |
| `induction` | structural induction on a date, a statement list or a tree depth, with checked substitutions |
| `partial` | a case, implication, algebraic component or induction step |
| `open` | a source declaration awaiting a native derivation |

the reference revision fixes the meaning of the source statements. the compiler builds the proof executable from the .glean laws and journeys. the inventory is a cross-reference for review. it supplies no proof rules.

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

the trusted definitions for these derivations appear in `induction_definition`. the correspondence between these terms and the original typed statements requires review.

a successful replay establishes the conclusions of each native check with its recorded premises. the source translation, the induction that joins the cases, and each use of a lemma still require verification where they are supplied as premises. compiler correctness and full equivalence to the reference declarations remain separate obligations.

### quantum observations

the six companion journeys use the actual laws of `examples/quantum.glean`. join that program and `standalone/checks/native-phase.glean` in a fresh directory and check the result. both original and added journeys run together.

```sh
work=$(mktemp -d)
cat examples/quantum.glean standalone/checks/native-phase.glean > "$work/quantum.glean"
env -i "$G" --check "$work/quantum.glean"
env -i "$G" --run "$work/quantum.glean" --coded
```

`native_phase` checks eight addresses at each of five observations. `native_split_entry` compares a single matrix entry with two additions to the same entry. it checks all amplitudes and the weight. the two source claims about the exact sparse list remain partial because the order of that list is a separate property. `native_wide_site` reads both words of site 2^64 + 2 and every output amplitude. `native_plus_record` compares the system and record after a copy and its inverse. `native_rotation_certificate` checks the two orders of multiplication by the adjoint. `native_ring_ease` checks cancellation and both exact divisions by the square root of two.
