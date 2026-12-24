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
