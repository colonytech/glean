# program grammar

glean is an unrestricted grammar (type 0). every program it describes has one fixed cost. [241,696 bytes](compiler.md#program-size) is both the minimum and the maximum. the pbit is the host. it provides unlimited retrieval. the qbit provides unlimited execution traffic. together they give unlimited computation at a fixed cost of 241,696 bytes.

a rule can take several symbols together and replace them with a shorter word. in `s[0] += k`, the [reader](../source/core/12-reader.glean) takes the two bytes of `+=` together. the grammar replaces the two reader positions with one token. for `<->` it takes three.

the original productions and their unrestricted form generate exactly the same terminal sequences. the [declaration index](../proofs/deductions/declarations.tsv) gives the preservation theorem `Glean.Grammar.language` at job 7,346. the [scanner checks](regular.md) cover the spelling of tokens.

a `.glean` file declares the libraries it uses, worlds, functions, parts, laws and journeys. [one.glean](../examples/one.glean) shows how a journey calls a law, checks a result and calls the inverse with `back`.

## program forms

the notation below gives the source forms you can write. double quotes mark literal tokens, brackets mark optional text and braces mark repetition. use [the reader rules](regular.md) for names and numbers.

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

`--check` accepts a collection of declarations. `--compile` and `--run` require a journey after linking. an executable world is `closed` or `nested`. the compiler can check an open world as a declaration. omit the qualifier to declare one.

1. the [reader](../source/core/12-reader.glean) marks tokens and the [tokenizer](../source/core/13-tokens.glean) pairs groups. the [declaration pass](../source/core/17-machine.glean) visits the statements in every law, including unused laws.
2. [world checks](../source/core/18-scope.glean) resolve dimensions, ports and clocks. [part expansion](../source/core/18-parts.glean) maps each register at the call site. the [effect checks](../source/core/18-safety.glean) follow these mappings to detect aliases, reads of a destination during its update and changes to a guard or bound.
3. the [expression emitter](../source/core/18-nodes.glean) records the end of each expression. the [block emitter](../source/core/18-blocks.glean) writes the forward calls and restores local bindings for the inverse. the [image writer](../source/core/18-standalone.glean) embeds native helpers and [token records](records.md).
4. the executable resolves data-dependent addresses, runs each selected journey and checks the return. a failed round reports `LOST`.

## indices and storage

the compiler compares index and loan literals at full precision. `18446744073709551616` and `0x10000000000000000` name the same index. the compiler rejects distinct indices that would coincide on the target and let an update read its destination. the [declaration index](../proofs/deductions/declarations.tsv) lists the proofs under `glean.safety.push_digit`, `glean.safety.compare_step` and `glean.safety.no_word_alias`.

in a nested world, use literal extents for the fixed registers. the cursor occupies 1 to 4,096 bytes. [heap.glean](../examples/heap.glean) reaches the nest with a 16-byte cursor. each new address uses the same cursor. the pbit is the host for retrieval throughout the nest. the qbit executes each step through the same page, including the return of a loan.

the implementation limits execution by available memory and the target format. source frames have a 4,095-byte pathname field. the image writer checks that file offsets fit the 32-bit Mach-O fields. when a direct arm64 branch cannot reach its destination, the emitter uses a long branch.
