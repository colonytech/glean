import glean.speak
open glean

/-! a ring that is not walked. every parcel goes round its own turn at its own rate, so a date is a rotor: two to the j dates
are one rung, and any date is as many rungs away as it has ones. a parcel is an address on the ring, and its rate is worked
out from the address, so none of them is kept anywhere: the sixteen an observer holds are moved, and no other. the way back
is the same rungs taken back -/

world ring closed where
  registers
    th[i < 4096] : u32              -- where each of the first 4,096 parcels is on its turn
    held[k < 16] : u32              -- the same for the sixteen an observer holds, wherever on the ring they are
    who[k < 16]  : i64              -- which sixteen
  fns
    rate(i) = (((i & 4294967295) * 40503 + ((i >> 32) & 4294967295) * 2531011 + 1013904223) & 4294967295) | 1
    rung(i, j) = j < 32 ? (rate(i) << j) & 4294967295 : 0

/-- rung j for the whole of the first 4,096: two to the j dates at once -/
law turns(j) of ring { each i < 4096 { th[i] += rung(i, j) } }
/-- the same rung for the sixteen that are held, and for no other -/
law looks(j) of ring { each k < 16 { held[k] += rung(who[k], j) } }
/-- n dates, crossed: one rung for every one in n, for the ring and for what is held -/
law crosses(n) of ring { rungs j of n { do turns  do looks } }
def main : IO Unit := speak "" ring [turns.c, looks.c, crosses.c]
