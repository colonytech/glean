# the token section

`bin/glean --ir source/core` emits the same row format that the compiler writes into a native program. it scans the sources, links imports and reads declarations before emitting the section. each token occupies five little-endian 64-bit fields. row numbers begin at 1. the section has no header, terminator or padding.

| byte offset | field | meaning |
| ---: | --- | --- |
| 0 | `digits` | 0 punctuation, 1 number, 2 name, 3 quoted string |
| 8 | `tok` | token value |
| 16 | `save` | partner index for a delimiter, inclusive last token at an implicit body start, otherwise zero |
| 24 | `libpos` | byte offset in the journey name pool, or zero |
| 32 | `wide` | original token width in bytes |

## what glean certifies

[records.glean](records.glean) defines the section as zero or more complete rows. in hexadecimal a row has one byte from `00 01 02 03`, seven zero bytes, then 32 unrestricted bytes. the empty section is legal. the expression uses union for the tag, concatenation for the columns and kleene star for repetition.

the 41-state machine starts and accepts at state 1. states 1 through 40 specify the next column. a legal byte advances the column, wrapping from 40 to 1. state 0 absorbs every error. the [certificate](regular.md) compares all 10,496 byte transitions against the independently constructed 86-node expression.

the compiler's [ircheck](../source/core/13z-ircheck.glean) reads ten 32-bit cells per row. masking off the low two bits of the first cell and taking the bitwise union with the second gives zero exactly when the tag is legal. `verify_record_columns` checks the implementation on every column and byte, 10,240 cases, plus seven spans at the boundaries of the guest’s 8,388,608-cell test buffer. the live compiler checks the size supplied by its allocator. [the lean model](../proof/model.lean) proves the correspondence for complete rows, acceptance exactly at valid boundaries and the storage check. a valid row may still have the wrong partner, width or value. source agreement is a separate check.

## check all compiler rows

start in the standalone directory and run the blocks in order. [stream.glean](stream.glean) passes every tag through the live recognizer. each eight-byte tag fits entirely in one 256-byte touch plane. the last plane carries zero padding. the final round checks the number of planes and the original byte length.

```sh
set -eu
umask 077
work=$(mktemp -d)
mkdir "$work/rows"
cp source/core/00-world.glean source/core/13z-ircheck.glean checks/stream.glean "$work/rows/"
bin/glean --ir source/core > "$work/core.ir"
n=$(wc -c < "$work/core.ir")
test "$n" -gt 0
dd if="$work/core.ir" of="$work/planes" bs=256 conv=sync 2>/dev/null
printf 'journey check_rows { each p < %d { touch check_plane(p, %d) } round { finish_section(%d) } }\n' \
  "$(((n+255)/256))" "$n" "$n" > "$work/rows/z.glean"
bin/glean --compile "$work/rows" > "$work/check"
chmod 700 "$work/check"
codesign -s - --timestamp=none -i org.glean.rows "$work/check"
env -i "$work/check" --touch "$work/planes"
```

the [core run](../evidence/binary/measure.log) checked 17,519,680 bytes, or 437,992 rows. the [walked run](../evidence/binary/walked-rows.log) returned the same trace, `c5b816717c5bed44`.

## compare the certificate with its own source

[member.glean](member.glean) reruns the compiler's `vmtoken` on one member without imports and with explicit braces. it checks every field, including the offsets of top-level journey names. implicit ends for single-statement bodies come from the later statement pass. the commands concatenate the same nine files used to build `bin/certify`. the two forms must emit identical records. this check stores both streams, so use a small source that fits in the guest store.

```sh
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
bin/glean --ir "$work/proof" > "$work/proof.ir"
bin/glean --ir "$src" > "$work/member.ir"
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
bin/glean --compile "$work/member" > "$work/bind"
chmod 700 "$work/bind"
codesign -s - --timestamp=none -i org.glean.members "$work/bind"
env -i "$work/bind" --touch "$work/both"
```

the [source replay](../evidence/binary/measure.log) matched all 14,276 rows to 49,198 bytes of certificate source. the journey returned `dd27ae91ecbf208a`.
