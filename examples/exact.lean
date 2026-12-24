import glean.speak
open glean

/-! numbers with thirty-two bits after the point. their product and their quotient are worked out on twice the width, a root is
the largest number whose square is not more, and a logarithm is found a bit at a time. the long side of a corner and the root of
a product keep their squares whole on twice the width, so small numbers lose nothing. the machine is never asked to round.
each is brought to a wire, read, and the wire given back -/

world exact closed where
  registers
    x[k < 4096] : i64
    y[k < 4096] : i64
    said[k < 4096, f < 6] : i64
    t[k] : i64 lent

part works of exact { t[0] ^= mulq(x[k], y[k])  t[1] ^= divq(x[k], y[k])  t[2] ^= sqrtq(x[k])  t[3] ^= log2q(x[k])  t[4] ^= hypq(x[k], y[k])  t[5] ^= rootq(x[k], y[k] < 0 ? 0 - y[k] : y[k]) }
law reads() of exact { each k < 4096 { borrow t[6] { do works  said[k, 0] ^= t[0]  said[k, 1] ^= t[1]  said[k, 2] ^= t[2]  said[k, 3] ^= t[3]  said[k, 4] ^= t[4]  said[k, 5] ^= t[5]  undo works } } }
def main : IO Unit := speak "" exact [reads.c]
