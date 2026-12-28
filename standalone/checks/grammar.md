# the standalone program grammar

`--compile` takes a source tree or one of the seven embedded libraries. the program must have a journey after imports are linked. the compiler can read a declaration collection such as its own core with `--ir`. the separate `--build-self` entry point takes a framed compiler tree. it uses a smaller language for emitting the compiler itself.

## program forms

the notation below uses double quotes for literal tokens, square brackets for optional text and braces for repetition. names and numbers follow the [reader rules](regular.md). blocks nest. a single statement may stand in place of a braced law, part or control body. use braces for a sequence and for a journey.

```text
program     = { declaration }
declaration = "use" name | world | part | law | journey
world       = "world" name ("closed" | "nested") "where"
              "registers" { register } [ "fns" { function } ]
register    = name "[" axis { "," axis } "]" ":" type [ qualifier ]
axis        = name [ "<" expression ]
type        = "i8" | "u8" | "i16" | "u16" | "i32" | "u32"
            | "i64" | "u64" | signed "..<" signed [ "as" name ]
signed      = [ "-" ] number
qualifier   = "lent" | "on" port | "struck" "at" expression "from" signed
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

journeys pass numbers and enclosing counters to laws. a law instruction carries up to seven numbers, as specified by the reference. numeric functions can call each other and use argument frames sized for each call. parts inherit their caller’s bindings and register mappings. [orbit](orbit.glean) exercises both. fixed axes use concrete extents for execution. a closed world may also reach sparse storage when it has laid registers of its own. a nested cursor occupies 1 through 4,096 bytes. foreign layouts, external tables and looks require a host.

## compilation and return

1. [the reader](../source/core/12-reader.glean) marks tokens and [the tokenizer](../source/core/13-tokens.glean) pairs groups. [the compiler pass](../source/core/17-machine.glean) scans declarations and visits every statement, including unused laws. it records block entries, expression boundaries and operation targets.
2. [world checks](../source/core/18-scope.glean) resolve ports, field types and clock reads. [part expansion](../source/core/18-parts.glean) composes each caller’s register mappings. [effect checks](../source/core/18-safety.glean) follow writes through those mappings. for instance, two distinct literal subscripts on one axis can prove that an update reads a different cell. a computed subscript starting with a digit still needs a separate check.
3. [expression emission](../source/core/18-nodes.glean) gives each token a branch and an exclusive end. a continuation stops at its recorded end. [block emission](../source/core/18-blocks.glean) writes the forward calls, restores local bindings for the inverse and pops each at its scope boundary. [the image writer](../source/core/18-standalone.glean) embeds native helpers and the [checked records](records.md). dynamic part mappings and data-dependent addresses are resolved by the executable.
4. the program runs the selected journeys and checks the way back. a failed round, a bad loan return and a malformed input have separate checks. static acceptance gives no guarantee that a journey will return. see the [comparison with the reference](decisions.md).

## storage and instruction ranges

the reader grows its input mapping and sizes the compiler registers from the source and imported libraries. if repeated calls need more space for part mappings, the compiler retries with twice the space before opening any ports. the emitter switches to long branches when an arm64 direct branch cannot reach the destination. function activations, loans, laid registers and sparse cells acquire space as needed.

execution still depends on available memory and the target format. the mach-o writer checks that its file offsets fit the 32-bit load-command fields. source frames retain the 4,095-byte pathname field. numeric recursion follows the kernel’s 1,048,576-frame rule. the [finite-state proofs](regular.md) concern languages of arbitrary length.

## change a native instruction

[sum](sum.glean) checks that five plus seven gives twelve. token 35 is the plus sign. the branch is at word `375 + 4900 + 2 * (35 - 1)` in this build. moving its target three words forward changes the operator to subtraction. the changed image must fail with the same trace as the corresponding source edit. run from the top of the package.

```sh
set -eu
umask 077
work=$(mktemp -d)
bin/glean --compile checks/sum.glean > "$work/intact"
cp "$work/intact" "$work/minus"
printf '\025' | dd of="$work/minus" bs=1 seek=21372 conv=notrunc 2>/dev/null
for name in intact minus
do
  chmod 700 "$work/$name"
  codesign -s - --timestamp=none -i org.glean.operator "$work/$name"
  codesign --verify --strict "$work/$name"
done
env -i "$work/intact"
result=0
env -i "$work/minus" > "$work/changed" 2>&1 || result=$?
test "$result" = 1
sed 's/5 + 7/5 - 7/' checks/sum.glean > "$work/edit.glean"
result=0
bin/glean --run "$work/edit.glean" --walked > "$work/expected" 2>&1 || result=$?
test "$result" = 1
cmp "$work/changed" "$work/expected"
cat "$work/changed"
```

the [observed traces](../evidence/build/operator.log) are `a913c8cd4dd6c45b` and `b8e831ed41b4f157`. [the paired call tests](../evidence/native/reachability.json) independently suppress forward and reverse instructions.

## refuse a malformed expression

```sh
set -eu
umask 077
work=$(mktemp -d)
sed 's/s\[0\] += k/when 0 { s[0 +] += k }/' checks/basic.glean > "$work/bad.glean"
result=0
bin/glean --compile "$work/bad.glean" > "$work/out" || result=$?
test "$result" = 15
test ! -s "$work/out"
```

[the grammar controls](../evidence/build/grammar.log) replace the update, the call or the law header in [basic](basic.glean). each refused row records its status and output length. the three accepted controls exercise a scoped counter, a reverse call and distinct literal indices.
