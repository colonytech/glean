# one grammar and sample corpus for glean language registration

the [unrestricted grammar](unrestricted.md) comes from the syntax declarations and the operator reader. run `make unrestricted` to check the rules and the [preservation theorem](preservation.lean).

the [glean compiler](../readme.md) reads one language. a line such as `use water` selects a built-in library. the [joined program](../law/library/joined.glean) shows how to use five of them in a single law. the grammar identifies the declaration and the language of the remaining lines stays the same.

open the sample files in an editor that uses the TextMate grammar. a declaration names the world, the registers it holds and the laws that act on them. a journey calls those laws. the editor can highlight a call before you build the program. run the compiler to check the registers and the return path.

to check the grammar from the root of the repository, run `make .build/tools/lang` and then `.build/tools/lang`. the checker reads each pattern and checks the language name, file extension and samples. `make verify` includes the same check.

| asset | scope / contents | validation |
| --- | --- | --- |
| `syntaxes/glean.tmlanguage.json` | textmate grammar (`scopeName: source.glean`) for closed and nested worlds, register layouts, pure `fns`, forward laws, journeys (`times`, `round`, `back`), reversible statements (`+=`, `-=`, `^=`, `<->`, `turn`, `trade`, `each`, `when`, `once`, `with`, `borrow`, `question`, `rungs`, `do`, `undo`), fixed-point / ieee-754 / 64-bit built-ins and lean-hosted comments | regex & json schema check |
| `linguist/languages.yml` | github linguist metadata stanza for `glean` (`.glean`, `type: programming`, `tm_scope: source.glean`) | yaml & deterministic id check |
| `linguist/samples/glean/` | closed-world `.glean` sample corpus from compiled closed worlds (`cursor.glean`, `braid.glean`, `ring.glean`) | sealed corpus structure check |
| [`tools/lang.c`](../tools/lang.c) | checks the textmate json and its patterns, the linguist stanza, and that every sample is glean and nothing else | `make verify` |
