import glean.speak
open glean

/-! three ordered places. the first two are left alone and each is used once on the third: what they say together is brought to
one place, read there, and the same steps backwards give the place back. any one of the three can be the one that is asked.
a reading taken on a borrowed wire leaves all three as they were, so it can be asked again, on another.
(ternary braiding of ordered dimensions, 10.5281/zenodo.25585728) -/

world braid closed where
  registers
    r[k < 4096] : u64             -- the first place of each of 4,096 threads, sixty-four strands wide
    s[k < 4096] : u64             -- the second
    z[k < 4096] : u64             -- the third
    said[k < 4096] : u64          -- what a reading found
    t[k] : u64 lent               -- a wire: nothing before it is borrowed and nothing after

/-- the relation is brought to the third place -/
law onto_z() of braid { each k < 4096 { z[k] ^= r[k]  z[k] ^= s[k] } }
/-- or to the first -/
law onto_r() of braid { each k < 4096 { r[k] ^= s[k]  r[k] ^= z[k] } }
/-- or to the second -/
law onto_s() of braid { each k < 4096 { s[k] ^= r[k]  s[k] ^= z[k] } }
/-- the same relation on a wire that belongs to none of them -/
part brings of braid { t[0] ^= r[k]  t[0] ^= s[k]  t[0] ^= z[k] }
/-- a reading: the wire is borrowed, the relation is brought to it and read, and the wire is given back as it was -/
law reads() of braid { each k < 4096 { borrow t[1] { do brings  said[k] ^= t[0]  undo brings } } }
def main : IO Unit := speak "" braid [onto_z.c, onto_r.c, onto_s.c, reads.c]
