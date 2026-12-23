import glean.speak
open glean

/-! a string that has been plucked. its height changes by its pace and its pace by its height, never by themselves, so it finds its way back -/

world wave where
  registers
    height[i < 1024] : i32
    pace[i < 1024]   : i32

law plucked of wave "wave *w" { height[512] += 1 << 20 }
law date of wave "wave *w" {
  each i < 1022 { pace[i + 1] += (height[i] - 2 * height[i + 1] + height[i + 2]) >> 2 }
  each i < 1024 { height[i] += pace[i] }
}
def main : IO Unit := speak "" wave [plucked.c, date.c]
