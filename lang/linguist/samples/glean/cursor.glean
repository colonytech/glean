import glean.speak
open glean

/- one root and the two children at a split. the world stays the same size at every depth. -/
world cursor nested where
  registers
    root[k < 1] : u64
    child[k < 2] : u64

law cross() of cursor {
  root[0] ^= child[1]
  child[0] <-> child[1]
}

def main : IO Unit := speak "" cursor [cross.c]
