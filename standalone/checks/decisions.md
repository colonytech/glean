# static decisions

`bin/glean --check path` reads a file or directory and returns after the static checks. the compiler writes no executable and runs no journey. the short form is `bin/glean path`. a valid input exits silently with status 0. a rejected program gives `bad` in uppercase on standard error and status 15. an unreadable path is a separate input error.

## what the check reads

[the reader](../source/core/12-reader.glean) and [declaration pass](../source/core/17-machine.glean) check syntax and build the symbol tables. [world checks](../source/core/18-scope.glean) track the ownership and dimensions of fields, clocks and ports. [part expansion](../source/core/18-parts.glean) follows the mapping at each call, including calls inside unused laws. [the effect pass](../source/core/18-safety.glean) checks for reads of a destination in its update, changes to a guard or bound, aliasing through renamed registers and violations of the rules for loans and answers.

a static decision follows the pinned kernel at the same stage. it can accept a collection with no journey or leave a value to be bound at execution. `--compile` and `--run` require an executable program. those modes also support the standalone library imports `liquidlight` and `softpoint` and forward references to parts. see [program forms](grammar.md) for the target and host boundaries.

index and loan comparisons use the full literal, including decimal, hexadecimal, octal and binary spellings. for instance, `18446744073709551616` and `0x10000000000000000` denote the same index. neither equals zero. [the conversion and comparison proofs](../proof/safety.lean) cover the carry, the first unequal limb and the loss of information in a single machine word. execution still uses machine arithmetic. the compiler rejects a pair of distinct indices when their difference disappears on the target and would allow a read of the destination.

## reproduce the comparison

the [arm64 package for the mac](https://git.colony.technology/glean/releases/download/native-a644561/glean-macos-arm64-a644561.zip) carries 753 source files in `checks/static.zip`. run this comparison in the extracted folder. [the log](../evidence/build/decisions.log) gives the relative path, the exit status from glean 0.14.0 at `effe42f`, the standalone status and the comparison result. the kernel accepted 317 and refused 436. the standalone checker made the same decision on each. the reference uses status 1 for these refusals. diagnostic wording and exit numbers differ.

```sh
set -eu
umask 077
work=$(mktemp -d)
unzip -q checks/static.zip -d "$work"
count=0
while read -r file reference expected result
do
  test -f "$work/$file"
  actual=0
  env -i bin/glean --check "$work/$file" > "$work/out" 2> "$work/err" || actual=$?
  test ! -s "$work/out"
  test "$actual" = "$expected"
  test "$result" = ok
  case "$reference/$actual" in
    0/0) test ! -s "$work/err" ;;
    1/15) test -s "$work/err" ;;
    *) exit 1 ;;
  esac
  count=$((count+1))
done < evidence/build/decisions.log
test "$count" = 753
```

to repeat a reference decision, run the pinned kernel with the file path as its sole argument. the tests cover both legal and illegal programs. agreement on this set is empirical. the [decision proofs](../proof/decision.lean) describe the modeled rules. they do not establish equivalence of the two implementations on every byte string.
