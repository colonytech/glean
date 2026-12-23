import glean.speak
open glean

/-! grains let go over a slope. each falls, strikes once, slides and comes to rest, and friction keeps what it takes in the heat -/

world fall where
  registers
    heat[i < 4096, c < 3] : i64
    x[i < 4096, c < 3]    : i32
    v[i < 4096, c < 3]    : i32
    met[i < 4096]         : i32 struck at t from -1
  tables
    push(i,c) is "push[$i][$c]" all "push"
    lies(i)   is "lies[$i]" all "lies"
  looks
    pushes()  is "pushes(w)" of x makes push, lies

law date of fall "fall *w, int64_t t" {
  with pushes() {
    each i < 4096 {
      each c < 3 { v[i,c] += push(i,c) }
      once met[i] when lies(i) { turn v[i,2]  trade v[i,2] by 5, heat[i,2] by 1 }       -- it strikes: a fifth of its pace comes back
      when met[i] >= 0 && t - met[i] < 160 { each c < 3 { trade v[i,c] by 8, heat[i,c] by 7 } }   -- and rubs: an eighth of it goes at every date
    }
  }
  each i < 4096 { each c < 3 { x[i,c] += v[i,c] } }
}
def main : IO Unit := speak "" fall [date.c]
