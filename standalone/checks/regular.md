# regular languages in glean

run `bin/certify` to check the scanner, reader and emitted [token records](records.md). the build combines five modules from the live compiler with four glean check files. the 16 journeys must all report `returned`. a failed comparison changes a register inside a round and exits with status 1.

## reproduce the certificate

from the standalone directory, run these commands in one shell. the signed result should match the supplied executable. each mode should produce the same trace after removing the coded mode's extra size report.

```sh
set -eu
umask 077
work=$(mktemp -d)
mkdir "$work/proof"
cp source/core/00-world.glean source/core/02-link.glean \
  source/core/03-lex.glean source/core/12-reader.glean \
  source/core/13z-ircheck.glean checks/04-certify.glean \
  checks/certify.glean checks/reader.glean checks/records.glean "$work/proof/"
env -i bin/glean --compile "$work/proof" > "$work/certify"
chmod 700 "$work/certify"
codesign -s - --timestamp=none -i org.glean.certificate "$work/certify"
codesign --verify --strict "$work/certify"
cmp "$work/certify" bin/certify
env -i "$work/certify" > "$work/native"
env -i bin/glean --run "$work/proof" --walked > "$work/walked"
env -i bin/glean --run "$work/proof" --coded > "$work/coded"
sed '/^the laws:/d' "$work/coded" > "$work/trace"
cmp "$work/native" "$work/walked"
cmp "$work/native" "$work/trace"
cat "$work/native"
```

the saved [native](../evidence/grammar/native.log), [walked](../evidence/grammar/walked.log) and [coded](../evidence/grammar/coded.log) runs agree. the command needs no source files to run those 16 journeys. rebuild it after changing the scanner or checks.

## what the certificate establishes

[certify.glean](certify.glean) assigns a position to each occurrence of a byte interval. the empty set and empty word need no positions. only the empty word accepts immediately. union combines alternatives. concatenation connects the exits of the left operand to the entries of the right. a nullable operand permits a bypass. kleene star accepts the empty word and connects each exit back to every entry.

these operations preserve finiteness. a deterministic state holds a set of possible next positions and an acceptance bit. consuming a byte takes the union of successors of all matching positions. the resulting state accepts if a matching position can end the word.

`certify` checks the expression tree, the initial state and every one-byte transition at every state, including the acceptance bits. equality at the empty word and preservation by one byte give equality on all finite words by induction. the implementation uses 26-bit node and state counts to keep the comparison sum in a signed word.

| expression | nodes | states | byte transitions |
| --- | ---: | ---: | ---: |
| decimal, binary, octal and hexadecimal literals | 35 | 10 | 2,560 |
| whitespace with overlapping alternatives and empty factors | 14 | 2 | 512 |
| punctuation of the self-build scanner | 43 | 7 | 1,792 |
| utf-8 with the reader's control-byte restrictions | 36 | 9 | 2,304 |
| identifier bytes | 20 | 3 | 768 |
| quoted strings with escapes | 14 | 5 | 1,280 |
| serialized token section | 86 | 41 | 10,496 |
| **total per mode** | | | **19,712** |

[reader.glean](reader.glean) calls the compiler's `rdcheck` to fill the encoding table. its states distinguish a scalar boundary, one to three ordinary continuation bytes, the special leads `e0 ed f0 f4` and rejection. the reader permits tab, line feed and carriage return among the ascii controls. the identifier and quoted-string tables come from `rdscan`. byte classes and encoding validity are separate conditions.

## compare the live scanners

the compiler's self-build scanner reads core modules in order. `link` replaces a line comment with spaces, keeps the line feed and adds a line feed at each member boundary. a trailing minus sign cannot start a comment across a member boundary.

`scan` uses two bytes of lookahead. it tracks the initial digit flag, operator tails and the special sixth token `registers`. a decimal word can continue for any number of digits. arithmetic uses the machine word. names through seven bytes fit inline. `intern` uses a trie for longer spellings, so a shared prefix cannot merge two names. the lexical decision is finite-state. retaining every spelling needs storage.

[04-certify.glean](04-certify.glean) compares the actual `link` and `scan` steps with an independent rule. the table lists executable cases per mode. the finite-state reduction uses the reads in those two parts.

| journey | cases | coverage |
| --- | ---: | --- |
| `certify_boundaries` | 4,096 | every byte at positions 1 through 8 with ending and continuing lookahead |
| `certify_widths` | 10,372 | prefix classes, long words, decimal continuations and the sixth token |
| `certify_lookahead` | 65,792 | all byte pairs plus every third byte after `<-` |
| `certify_operator_tail` | 4,096 | both skip counts with every byte at all eight positions |
| `certify_comments` | 1,280 | opening, continuation, line feed and end of member |
| **self-build scanner** | **85,636** | |
| `certify_reader` | 3,328 | literal and whitespace states plus identifier starts and continuations |
| `certify_reader_lookahead` | 68,096 | all byte pairs, every third byte for the two long operators and three radix prefixes, five continuation phases |
| `certify_reader_tail` | 3,584 | quotes, escapes, comments at representative depths and multi-byte token tails |
| **ordinary reader** | **75,008** | |

the byte transport retains the pinned reader’s marks. the compiler follows `rdtoken` for numeral separators and escaped identifiers. these extensions have separate comparisons. a lone double quote inside an escaped identifier can open a string in the transport scanner, so framing that example can fail even when compilation succeeds.

## check a deliberate fault

use a separate copy of the certificate from the replay above. change the word mask to admit tag 4. the native control must exit 1 and report a failed round.

```sh
cp -r "$work/proof" "$work/fault"
sed 's/4294967292/4294967288/' "$work/proof/13z-ircheck.glean" > "$work/fault/13z-ircheck.glean"
bin/glean --compile "$work/fault" > "$work/bad"
chmod 700 "$work/bad"
codesign -s - --timestamp=none -i org.glean.failure "$work/bad"
result=0
env -i "$work/bad" verify_record_columns > "$work/out" 2> "$work/err" || result=$?
test "$result" = 1
grep -i lost "$work/out"
grep 'a round did not come back' "$work/err"
```

the [mutation log](../evidence/grammar/negative.log) lists 14 changes in three modes. each one lost its round. the controls include reinstating the old decimal limit and merging distinct names. the [independent run](../evidence/grammar/independent.log) compares the same 16 journeys with the pinned kernel.

## nesting

the regularity result covers the languages in the expression table. the complete source grammar also matches delimiters and nested comments. fix the surrounding text of an expression such as `child[1]` and add any number of opening parentheses before it. a suffix with exactly that many closing parentheses distinguishes this prefix from every prefix of a different depth. no finite automaton can distinguish all such prefixes. [the nesting proof](../proof/model.lean) formalizes this argument in `glean.nesting.beyond_finite`. the parser uses storage to match nested groups.
