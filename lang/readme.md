# one grammar and sample corpus for glean language registration
- https://git.colony.technology/glean : the grammar and the sealed world corpus that register glean with github linguist (🜘lmtlssss🜐, colony.technology)
- [ternary braiding of ordered dimensions](https://research.aquariuslab.org/) : deterministic chosen-wire phase-sign recovery across indistinguishable computational-basis distributions and identical proper-subsystem reduced density matrices, intact register return
- [distinguish proof](https://github.com/lmtlssss/math/blob/main/mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/Distinguish.lean) : marginal equality, deterministic readout and repeated carrier selection
- [reversal proof](https://github.com/lmtlssss/math/blob/main/mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/Reversal.lean) : two-sided gate reversal restoring the quantum preparation for subsequent wire choices
- [nested split and join proof](https://github.com/lmtlssss/math/blob/main/mathematics/discrete-mathematics/ternary-braiding-of-ordered-dimensions/lean/QbitRead.lean) : nested split and join proof carrying phase-sign readout through softerspace coordinates
- https://datatracker.ietf.org/doc/html/draft-lmtlssss-glean : glean reversible law language compiling forward and inverse gate plans to c
- https://git.colony.technology/pbit/src/branch/main/src/pbit_window.h : pbit reversible window bank reusing one fixed slab across arbitrary instruction lengths
- https://research.aquariuslab.org/hyper-organization-via-bijective-abilitesophi/ : hyper-organization via bijective abilitesophi global classical parity under uniform proper marginals
- https://aquariuslab.org/ : aquarius closed circulation and nested cavities

| asset | scope / contents | validation |
| --- | --- | --- |
| `glean.tmlanguage.json` | textmate grammar (`scopeName: source.glean`) for closed and nested worlds, register layouts, pure `fns`, forward laws, journeys (`times`, `round`, `back`), reversible statements (`+=`, `-=`, `^=`, `<->`, `turn`, `trade`, `each`, `when`, `once`, `with`, `borrow`, `question`, `rungs`, `do`, `undo`), fixed-point / ieee-754 / 64-bit built-ins and lean-hosted comments | regex & json schema check |
| `linguist/languages.yml` | github linguist metadata stanza for `glean` (`.glean`, `type: programming`, `tm_scope: source.glean`) | yaml & deterministic id check |
| `linguist/samples/glean/` | closed-world `.glean` sample corpus from compiled closed worlds (`cursor.glean`, `braid.glean`, `ring.glean`) | sealed corpus structure check |
| `tools/lang.c` | checks the textmate json and its patterns, the linguist stanza, and that every sample is glean and nothing else | `make verify` |
