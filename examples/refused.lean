import glean.speak
open glean

/-! laws that would lose something. each is refused, and says why -/

world small where
  registers
    x[i < 64]   : i32
    v[i < 64]   : i32
    n[z < 1]    : i32
    d[k < 8]    : 0..<100
    met[i < 64] : u16 struck at t + 1 from 0
  tables
    pull(i) is "pull[$i]" all "pull"
  looks
    pulls() is "pulls(w)" of x makes pull

-- v is changed by what v itself says
law a1 of small "small *w" { v[0] += v[0] * 3 }
-- v is changed by what v itself says
law a2 of small "small *w" { each i < 63 { v[i] += v[i + 1] } }
-- pulls is handed x, and its part of the step changes x
law a3 of small "small *w" { with pulls() { each i < 64 { v[i] += pull(i)  x[i] += v[i] } } }
-- n is changed inside, so the way back would not know how many
law a4 of small "small *w" { each i < n[0] { n[0] += 1 } }
-- x is changed inside, so the way back would find another k
law a5 of small "small *w" { let k = x[0]  x[k] += 1 }
-- v is changed inside, so the way back could not tell whether it was so
law a6 of small "small *w" { when v[0] > 7 { v[1] += 1 } }
-- v and x trade by what x says, and x is one of them
law a7 of small "small *w" { trade v[0] by x[1], x[0] by 7 }
-- met is struck and then changed
law a8 of small "small *w, int64_t t" { once met[0] when 1 { met[1] += 1 } }
-- d is not held in whole bits, so its bits can not be flipped
law a9 of small "small *w" { d[0] ^= 5 }
-- d and x do not hold the same numbers, so they can not change places
law b1 of small "small *w" { d[0] <-> x[0] }

world shut closed where
  registers
    a[i < 4] : i32
    t[k] : i32 lent
-- shut is closed, and outside is not written in glean. say it under fns
law c1(k) of shut { a[0] += outside(k) }
-- shut is closed: a law of it names what it is given, as  law name(a, b) of shut
law c2 of shut "shut *w" { a[1] += 1 }
-- t is lent: it is nothing before and nothing after, and here it is used without being borrowed
law c3() of shut { t[0] ^= a[0] }
-- t[2] is past the 2 that were borrowed
law c4() of shut { borrow t[2] { t[2] ^= a[0]  t[2] ^= a[0] } }
