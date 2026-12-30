# program grammar

a `.glean` file declares worlds, functions, parts, laws and journeys. [one.glean](../examples/one.glean) shows how a journey calls a law, checks a result and calls the inverse with `back`.

## program forms

the grammar below describes executable programs. double quotes mark literal tokens, brackets mark optional text and braces mark repetition. use [the reader rules](regular.md) for names and numbers.

keep a name next to its opening bracket or parenthesis, as in `place[0]` and `figure()`. a law, part or control body may contain one statement without braces. enclose a sequence in braces. a journey always has braces.

```text
program     = { declaration }
declaration = "use" name | world | part | law | journey
world       = "world" name ("closed" | "nested") "where"
              "registers" { register } [ "fns" { function } ]
register    = name "[" axis { "," axis } "]" ":" type [ qualifier ] [ clock ]
axis        = name [ "<" expression ]
type        = "i8" | "u8" | "i16" | "u16" | "i32" | "u32"
            | "i64" | "u64" | signed "..<" signed [ "as" name ]
signed      = [ "-" ] number
qualifier   = "lent" | "on" port
clock       = "struck" "at" expression "from" signed
function    = name parameters "=" expression
parameters  = "(" [ name { "," name } ] ")"
part        = "part" name [ "of" name ] body
law         = "law" name parameters "of" name body
body        = "{" { statement } "}" | statement
statement   = place ("+=" | "-=" | "^=") expression
            | "turn" place | place "<->" place
            | "trade" place "by" expression "," place "by" expression
            | "let" name "=" expression
            | "each" name "<" expression body
            | "rungs" name "of" expression body
            | "when" expression body | "once" place "when" expression body
            | "borrow" loan body | "question" name [ "on" loan ] body
            | ("do" | "undo") name [ "where" mapping { "," mapping } ]
loan        = name "[" number "]"
mapping     = name "=" name
place       = name "[" expression { "," expression } "]"
arguments   = "(" [ expression { "," expression } ] ")"
journey     = "journey" name group
group       = "{" { item } "}"
item        = [ "back" ] name arguments | port | "round" group
            | "each" name "<" expression group | expression "times" group
port        = "touch" | "light" | "sound"
```

an expression starts with a number, local name, place, function call, parenthesized expression or a prefix operator. in descending binding order the operators are unary `! - ~`, multiplicative `* / %`, additive `+ -`, shifts `<< >>`, comparisons `< <= > >= == !=`, bitwise `&`, `^`, `|`, logical `&&`, `||` and conditional `? :`. group comparisons explicitly. the logical and conditional operators skip unselected operands at execution. the compiler checks syntax in both arms.

a law instruction carries up to seven numbers. journeys can pass enclosing loop counters to laws. numeric functions can call one another. a part uses the caller’s bindings and register mappings. [orbit](../checks/orbit.glean) shows both kinds of call.

## checking and execution

`--check` accepts a collection of declarations. `--compile` and `--run` require a journey after linking. an executable world is `closed` or `nested`. the compiler can check an `open` world as a declaration.

1. the [reader](../source/core/12-reader.glean) marks tokens and the [tokenizer](../source/core/13-tokens.glean) pairs groups. the [declaration pass](../source/core/17-machine.glean) visits the statements in every law, including unused laws.
2. [world checks](../source/core/18-scope.glean) resolve dimensions, ports and clocks. [part expansion](../source/core/18-parts.glean) maps each register at the call site. the [effect checks](../source/core/18-safety.glean) follow these mappings to detect aliases, reads of a destination during its update and changes to a guard or bound.
3. the [expression emitter](../source/core/18-nodes.glean) records the end of each expression. the [block emitter](../source/core/18-blocks.glean) writes the forward calls and restores local bindings for the inverse. the [image writer](../source/core/18-standalone.glean) embeds native helpers and [token records](records.md).
4. the executable resolves data-dependent addresses, runs each selected journey and checks the return. a failed round reports `LOST`.

## indices and storage

the compiler compares index and loan literals at full precision. `18446744073709551616` and `0x10000000000000000` name the same index. the compiler rejects distinct indices that would coincide on the target and let an update read its destination. the [declaration index](../proofs/deductions/declarations.tsv) lists the proofs under `glean.safety.push_digit`, `glean.safety.compare_step` and `glean.safety.no_word_alias`.

in a nested world, use literal extents for the fixed registers. the cursor occupies 1 to 4,096 bytes. sparse cells and loan storage grow as needed. the size of the cursor is independent of the number of sparse cells.

the implementation limits execution by available memory and the target format. source frames have a 4,095-byte pathname field. the image writer checks that file offsets fit the 32-bit Mach-O fields. when a direct arm64 branch cannot reach its destination, the emitter uses a long branch.
