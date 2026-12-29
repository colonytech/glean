# the unrestricted grammar of glean

`make GLEAN_REFERENCE=1 unrestricted` builds glean from its own source on macos arm64. the [production reader](production.lean) reads the [syntax declarations](../src/glean/speak.lean). glean walks the checking laws, runs the coded laws and compiles the check into a standalone program. each journey returns the same trace.

## the rule

a type 0 grammar has a finite alphabet, a start variable and a finite set of productions. the left side of each production contains a variable. a rule can replace several symbols together with a shorter word. the right side can be empty.

take `s[0] += k`. the update declaration places two consecutive reader positions between the destination and the expression. the [reader](../standalone/source/core/12-reader.glean) takes the bytes 43 and 61 together. the production for those two positions gives the single token `+=`. for `<->` it takes three. the [spelling check](spelling.glean) calls the compiler's own `rdscan` for every compound token.

the [certificate](unrestricted.glean) reads the length and every symbol of each side. a positive number names a variable and a negative number names a terminal. glean checks the paths from the start and towards terminal words by following strictly decreasing ranks. the positions of an operator occur together in order. the contraction consumes them together.

## what the check covers

| object | count |
| --- | ---: |
| syntax declarations | 64 |
| variables | 171 |
| terminals | 77 |
| productions | 647 |
| compound tokens | 13 |

`program` starts a sequence of commands. the reader expands optional groups, lists, repetition and expression precedence. identifiers, numbers, strings and documentation comments are token classes. spacing, indentation, name resolution and reversible effects have separate checks. the [production list](productions.txt) gives the rule number, source line and rewrite. line zero identifies the start rules and scanner contractions.

the [preservation theorem](preservation.lean) proves that the original table and the unrestricted table generate exactly the same terminal sequences. it applies to every finite table of the stated form. the executable check uses the extracted declarations for this revision. type 0 describes this grammar. the same language can have a more restricted grammar.

## replay

from the repository root, run `make unrestricted`. inspect `.build/grammar/productions.txt`, `.build/grammar/preservation.log` and `.build/grammar/native`. the [standalone download](https://git.colony.technology/glean/releases/download/binary-08659d8/glean-macos-arm64-08659d8.zip) includes the generated journey. from its extracted folder, run `bin/unrestricted` or `bin/glean --run checks/unrestricted.glean --walked`.

the [record](unrestricted.log) includes runs with an empty head, a missing rule, an extra entry, a missing symbol, an invalid alphabet, an altered operator and disconnected derivations. each damaged case lost its round. the original returned `7ae6fd68a853b4e3`.

## derive a program

download the [arm64 mac companion](https://git.colony.technology/glean/releases/download/binary-08659d8/glean-derivation-arm64-08659d8.zip) and open `checks/derivation.md`. `bin/derive` checks the rule number, terminal id and exact bytes for each compound token. swapping `+=` and `-=` preserves the width but fails the spelling check.

the journey starts at variable 1 and uses rule 634 twice. each time it replaces variables 144 and 145 with terminal −7. after 89 rewrites and 61 terminal reads, the pending word is empty. the native program and both execution modes return `4c408d801418430c`. the companion includes the glean source, the lean proof and the results of 32 changes to the rules, the derivation and the input.
