import glean.speak
open glean

/-! what is lent comes back. two laws take the same reading on a borrowed wire. the first is strung: a part is brought to the wire,
the wire is read, and the part is undone. that is seen in its form, so its run is asked nothing (`strung_nothing`). the second gives
the wire back by a longer road. the wire is nothing again there too, and this time the run is asked. -/

world lent closed where
  registers
    a[k < 4096] : u64             -- what is read
    said[k < 4096] : u64          -- what a reading found
    t[k] : u64 lent               -- a wire: nothing before it is borrowed and nothing after

/-- twice what a place says, on the wire -/
part brings of lent { t[0] ^= a[k]  t[0] += a[k] }
/-- strung: a braid, a reading, and the braid's way back -/
law reads() of lent { each k < 4096 { borrow t[1] { do brings  said[k] ^= t[0]  undo brings } } }
/-- the same reading. the wire goes back by a longer road, which is no way back of what brought it -/
law asks() of lent { each k < 4096 { borrow t[1] { do brings  said[k] ^= t[0]  t[0] -= a[k]  t[0] += a[k]  undo brings } } }
def main : IO Unit := speak "" lent [reads.c, asks.c]
