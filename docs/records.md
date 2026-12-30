# token records

`.build/native/glean --ir source/core` emits the same row format that the compiler writes into a native program. it scans the sources, links imports and reads declarations before emitting the section. each token occupies five little-endian 64-bit fields. row numbers begin at 1. the section has no header, terminator or padding.

| byte offset | field | meaning |
| ---: | --- | --- |
| 0 | `digits` | 0 punctuation, 1 number, 2 name, 3 quoted string |
| 8 | `tok` | token value |
| 16 | `save` | partner index for a delimiter, inclusive last token at an implicit body start, otherwise zero |
| 24 | `libpos` | byte offset in the journey name pool, or zero |
| 32 | `wide` | original token width in bytes |

## what glean certifies

[records.glean](../checks/records.glean) defines the section as zero or more complete rows. in hexadecimal a row has one byte from `00 01 02 03`, seven zero bytes, then 32 unrestricted bytes. the empty section is legal. the expression uses union for the tag, concatenation for the columns and kleene star for repetition.

the 41-state machine starts and accepts at state 1. states 1 through 40 specify the next column. a legal byte advances the column, wrapping from 40 to 1. state 0 absorbs every error. the [certificate](regular.md) compares all 10,496 byte transitions against the independently constructed 86-node expression.

the compiler's [ircheck](../source/core/13z-ircheck.glean) reads ten 32-bit cells per row. masking off the low two bits of the first cell and taking the bitwise union with the second gives zero exactly when the tag is legal. `verify_record_columns` checks the implementation on every column and byte, 10,240 cases, plus seven spans at the boundaries of the guest’s 8,388,608-cell test buffer. the compiler checks the size supplied by its allocator. see `glean.records.certified` in the [declaration index](../proofs/deductions/declarations.tsv).

a well-formed row can still contain the wrong partner, width or token value. the second check below compares those fields with the source.

## check the compiler core

after [building glean](../readme.md#build-and-run), run both blocks from the repository root in the same shell. [stream.glean](../checks/stream.glean) passes every tag through the live recognizer. each eight-byte tag fits entirely in one 256-byte touch plane. the last plane carries zero padding. the final round checks the number of planes and the original byte length. look for `check_rows` and `returned`.

```sh
set -eu
umask 077
work=$(mktemp -d)
mkdir "$work/rows"
cp source/core/00-world.glean source/core/13z-ircheck.glean checks/stream.glean "$work/rows/"
.build/native/glean --ir source/core > "$work/core.ir"
n=$(wc -c < "$work/core.ir")
test "$n" -gt 0
dd if="$work/core.ir" of="$work/planes" bs=256 conv=sync 2>/dev/null
printf 'journey check_rows { each p < %d { touch check_plane(p, %d) } round { finish_section(%d) } }\n' \
  "$(((n+255)/256))" "$n" "$n" > "$work/rows/z.glean"
.build/native/glean --compile "$work/rows" > "$work/check"
chmod 700 "$work/check"
codesign -s - --timestamp=none -i org.glean.rows "$work/check"
env -i "$work/check" --touch "$work/planes"
```

## compare the certificate with its own source

[member.glean](../checks/member.glean) reruns the compiler's `vmtoken` on one member without imports and with explicit braces. it checks every field, including the offsets of top-level journey names. implicit ends for single-statement bodies come from the later statement pass. the commands concatenate the same nine files used to build [the certificate](regular.md). the two forms must emit identical records. `LC_ALL=C` keeps the file order consistent across locales. the final journey reports `check_member` and `returned`.

```sh
export LC_ALL=C
mkdir "$work/proof" "$work/member"
cp source/core/00-world.glean source/core/02-link.glean \
  source/core/03-lex.glean source/core/12-reader.glean \
  source/core/13z-ircheck.glean checks/04-certify.glean \
  checks/certify.glean checks/reader.glean checks/records.glean "$work/proof/"
cp source/core/00-world.glean source/core/12-reader.glean \
  source/core/13-tokens.glean source/core/13z-ircheck.glean checks/stream.glean "$work/member/"
cp checks/member.glean "$work/member/zz-member.glean"
src="$work/all.glean"
cat "$work"/proof/*.glean > "$src"
.build/native/glean --ir "$work/proof" > "$work/proof.ir"
.build/native/glean --ir "$src" > "$work/member.ir"
cmp "$work/proof.ir" "$work/member.ir"
s=$(wc -c < "$src")
n=$(wc -c < "$work/member.ir")
dd if="$src" bs=256 conv=sync > "$work/both" 2>/dev/null
dd if="$work/member.ir" bs=256 conv=sync >> "$work/both" 2>/dev/null
printf 'journey check_member {
  each p < %d { touch load_source_plane(p) }
  each p < %d { touch load_token_plane(p) }
  round { read_section(%d) }
  round { bind_records(%d, %d) }
}\n' "$(((s+255)/256))" "$(((n+255)/256))" "$n" "$s" "$((n/40))" > "$work/member/zzz-run.glean"
.build/native/glean --compile "$work/member" > "$work/bind"
chmod 700 "$work/bind"
codesign -s - --timestamp=none -i org.glean.members "$work/bind"
env -i "$work/bind" --touch "$work/both"
```
