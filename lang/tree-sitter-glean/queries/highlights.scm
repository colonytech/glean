(line_comment) @comment
(block_comment) @comment
(string) @string
(number) @number
(machine_type) @type.builtin

(world_decl name: (identifier) @type)
(law_decl name: (identifier) @function)
(part_decl name: (identifier) @function)
(fn_decl name: (identifier) @function)

[
  "import"
  "open"
  "world"
  "closed"
  "nested"
  "where"
  "registers"
  "fns"
  "tables"
  "looks"
  "law"
  "part"
  "of"
  "is"
  "all"
  "makes"
  "lent"
  "struck"
  "at"
  "from"
  "as"
  "def"
  "speak"
] @keyword

[
  "each"
  "when"
  "let"
  "once"
  "with"
  "rungs"
  "borrow"
  "do"
  "undo"
  "turn"
  "trade"
  "by"
] @keyword.control

[
  "+="
  "-="
  "^="
  "<->"
  "..<"
] @operator
