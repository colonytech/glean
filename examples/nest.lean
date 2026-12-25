import glean.speak
open glean

/- a cursor and the nest it reaches. x and far have a place at every address: they are of the nest. the cursor holds how many
   places are laid and what they come to, and it is the same sixteen bytes however far the nest goes. -/
world heap nested where
  registers
    count[k < 1] : u64
    sum[k < 1] : i64
    x[v] : i64
    far[v] : i32

/- a new place at the end -/
law lay(value) of heap {
  x[count[0]] += value
  count[0] += 1
}

/- every place moved by the same amount, and what they come to -/
law shift(step) of heap {
  each v < count[0] { x[v] += step }
  each v < count[0] { sum[0] += x[v] }
}

/- each place carried to the place it names: where a place is, is a number like any other -/
law carry(to) of heap {
  each v < count[0] { far[(x[v] & 1048575) + to] -= x[v] }
}

/- two places change places -/
law trade2(a, b) of heap {
  x[a] <-> x[b]
}

def main : IO Unit := speak "" heap [lay.c, shift.c, carry.c, trade2.c]
