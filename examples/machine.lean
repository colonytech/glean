import glean.speak
open glean

/-! numbers the way a machine holds them. a single is its thirty-two bits with the sign carried up, a double is its sixty-four,
and what is no number has one pattern. the words are the standard's own: a sum, a difference, a product, a quotient, what is
left, which of two is more, a product and a sum made at once, a root, and each kind made from another. each is the one answer
the standard names, so any two machines say the same. a whole number of sixty-four bits is carried around at the ends. each
is brought to a wire, read, and the wire given back -/

world machine closed where
  registers
    x[k < 4096] : i64
    y[k < 4096] : i64
    z[k < 4096] : i64
    said[k < 4096, f < 30] : i64
    t[k] : i64 lent

part singles of machine { t[0] ^= addf(x[k], y[k])  t[1] ^= subf(x[k], y[k])  t[2] ^= mulf(x[k], y[k])  t[3] ^= divf(x[k], y[k])  t[4] ^= remf(x[k], y[k])  t[5] ^= cmpf(x[k], y[k])  t[6] ^= fmaf(x[k], y[k], z[k])  t[7] ^= ftod(x[k])  t[8] ^= ftoi(x[k])  t[9] ^= ftol(x[k])  t[10] ^= itof(x[k])  t[11] ^= ltof(x[k]) }
part doubles of machine { t[12] ^= addd(x[k], y[k])  t[13] ^= subd(x[k], y[k])  t[14] ^= muld(x[k], y[k])  t[15] ^= divd(x[k], y[k])  t[16] ^= remd(x[k], y[k])  t[17] ^= cmpd(x[k], y[k])  t[18] ^= fmad(x[k], y[k], z[k])  t[19] ^= sqrtd(x[k])  t[20] ^= dtof(x[k])  t[21] ^= dtoi(x[k])  t[22] ^= dtol(x[k])  t[23] ^= itod(x[k])  t[24] ^= ltod(x[k]) }
part wholes of machine { t[25] ^= addl(x[k], y[k])  t[26] ^= subl(x[k], y[k])  t[27] ^= mull(x[k], y[k])  t[28] ^= shll(x[k], y[k])  t[29] ^= shrl(x[k], y[k]) }
law reads() of machine { each k < 4096 { borrow t[30] { do singles  do doubles  do wholes  said[k, 0] ^= t[0]  said[k, 1] ^= t[1]  said[k, 2] ^= t[2]  said[k, 3] ^= t[3]  said[k, 4] ^= t[4]  said[k, 5] ^= t[5]  said[k, 6] ^= t[6]  said[k, 7] ^= t[7]  said[k, 8] ^= t[8]  said[k, 9] ^= t[9]  said[k, 10] ^= t[10]  said[k, 11] ^= t[11]  said[k, 12] ^= t[12]  said[k, 13] ^= t[13]  said[k, 14] ^= t[14]  said[k, 15] ^= t[15]  said[k, 16] ^= t[16]  said[k, 17] ^= t[17]  said[k, 18] ^= t[18]  said[k, 19] ^= t[19]  said[k, 20] ^= t[20]  said[k, 21] ^= t[21]  said[k, 22] ^= t[22]  said[k, 23] ^= t[23]  said[k, 24] ^= t[24]  said[k, 25] ^= t[25]  said[k, 26] ^= t[26]  said[k, 27] ^= t[27]  said[k, 28] ^= t[28]  said[k, 29] ^= t[29]  undo wholes  undo doubles  undo singles } } }
def main : IO Unit := speak "" machine [reads.c]
