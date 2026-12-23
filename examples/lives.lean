import glean.speak
open glean

/-! friction, for ever, in the same few registers. a throw is flown, what came of it is kept, and then the flight is undone. the heat it
made goes back into the pace it came from, so the registers are empty again and the next throw takes them -/

world lives where
  registers
    far[i < 64]  : i64
    heat[i < 64] : i64
    x[i < 64]    : i32
    v[i < 64]    : i32

law flight of lives "lives *w, int32_t n" {
  each t < 200 {
    each i < 64 { v[i] += gust(i, n, t)  trade v[i] by 16, heat[i] by 15 }
    each i < 64 { x[i] += v[i] }
  }
}
law thrown of lives "lives *w, int32_t n" {
  each i < 64 { v[i] += pace(i, n) }
  do flight
  each i < 64 { far[i] += x[i] }
  undo flight
  each i < 64 { v[i] -= pace(i, n) }
}
def main : IO Unit := speak "" lives [thrown.c]
