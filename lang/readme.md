# glean language registration assets

canonical grammar, lexer, parser, and sample corpus assets for registering `glean` (`.glean`) across github linguist, tree-sitter, and pygments.

## contents

- `glean.tmlanguage.json` — textmate grammar (`scopeName: source.glean`) covering closed and nested worlds, register layouts, pure `fns`, forward laws, reversible statements (`+=`, `-=`, `^=`, `<->`, `turn`, `trade`, `each`, `when`, `once`, `with`, `borrow`, `rungs`, `do`, `undo`), fixed-point/ieee-754/64-bit built-ins, and lean-hosted comments.
- `linguist/languages.yml` — github linguist metadata stanza for `glean` (`.glean`, `type: programming`, `tm_scope: source.glean`).
- `linguist/samples/glean/` — verified closed-world `.glean` sample corpus drawn directly from compiled closed worlds (`cursor.glean`, `braid.glean`, `ring.glean`).
- `tree-sitter-glean/` — tree-sitter starter grammar (`grammar.js`), syntax highlighting queries (`queries/highlights.scm`), and corpus tests (`test/corpus/basic.txt`).
- `pygments/` — pygments `RegexLexer` package (`glean_lexer.py`, `pyproject.toml`, `test_glean_lexer.py`).
- `test_lang.py` — automated validation suite checking textmate json and regex compilation, linguist yaml syntax, sample corpus structure, tree-sitter grammar loading, and pygments lexer tokenization.

## verify

```sh
python3 lang/test_lang.py
```
