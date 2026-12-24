import glean.speak
open glean

/-! numbers with thirty-two bits after the point. their product and their quotient are worked out on twice the width, a root is
the largest number whose square is not more, and a logarithm is found a bit at a time: the machine is never asked to round.
each is brought to a wire, read, and the wire given back -/

world exact closed where
  registers
    x[k < 4096] : i64
    y[k < 4096] : i64
    said[k < 4096, f < 4] : i64
    t[k] : i64 lent

part works of exact { t[0] ^= mulq(x[k], y[k])  t[1] ^= divq(x[k], y[k])  t[2] ^= sqrtq(x[k])  t[3] ^= log2q(x[k]) }
law reads() of exact { each k < 4096 { borrow t[4] { do works  said[k, 0] ^= t[0]  said[k, 1] ^= t[1]  said[k, 2] ^= t[2]  said[k, 3] ^= t[3]  undo works } } }
def main : IO Unit := speak "" exact [reads.c]
