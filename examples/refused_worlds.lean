import glean.speak
open glean

/-! worlds that say they are closed and are not. each is refused where it is named, in the words above it -/

-- loose is closed: it has no tables and no looks. what a look found is a law, done and undone
world loose closed where
  registers
    a[i < 4] : i32
  tables
    far(i) is "F->far[$i]"

-- lent is closed: b is laid here, with how many of it there are
world lent closed where
  registers
    a[i < 4] : i32
    b[] : i32 is "S->b"

-- leans is closed, and outside is not written in glean. say it under fns
world leans closed where
  registers
    a[i < 4] : i32
  fns
    twice(k) = outside(k) * 2

-- peeks reads a register. a fn is worked out from numbers alone
world keeps where
  registers
    a[i < 4] : i32
  fns
    peeks(k) = a[k] + 1


-- t is lent: it is written  name[k] : numbers lent  and is laid where it is borrowed
world wide closed where
  registers
    a[i < 4] : i32
    t[k < 8] : i32 lent

-- vector needs the literal extent 1 or 2 in a nested cursor
world dense nested where
  registers
    vector[i < 128] : u64

-- cells needs one index in a nested cursor
world matrix nested where
  registers
    cells[i < 2, j < 2] : u64

-- roots needs the literal extent 1 or 2 in a nested cursor
world symbolic nested where
  registers
    roots[i < count] : u64

-- side belongs to the nested cursor. declare it here as a scalar or child pair
world borrowed nested where
  registers
    side[k] : u64 lent

-- root belongs to the nested cursor. declare it here as a scalar or child pair
world remote nested where
  registers
    root[k < 1] : u64 is "other->root[$k]"

-- adrift needs a closed cursor of 1 to 4096 bytes with one or two places per register, and one address for a register of the nest
world adrift nested where
  registers
    x[v] : i64

-- outside is closed: it has no tables and no looks
world outside nested where
  registers
    root[k < 1] : u64
  tables
    value(k) is "U->value[$k]"
