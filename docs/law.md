# laws

a law says how a world changes from one date to the next. in softspace the way back is as much a part of a law as the way out. in c you write both, and nothing but care keeps them the same. in glean you write the way out. the way back is the same text read from its end, and the compiler holds the proof that it returns.

```lean
import glean.speak
open glean

world wave where
  registers
    height[i < 1024] : i32
    pace[i < 1024]   : i32

law date of wave "wave *w" {
  each i < 1022 { pace[i + 1] += (height[i] - 2 * height[i + 1] + height[i + 2]) >> 2 }
  each i < 1024 { height[i] += pace[i] }
}
def main : IO Unit := speak "" wave [date.c]
```

`glean --law wave.lean` checks it and prints c: a type `wave` whose every byte is a register's, `date` and `date_back`. there is nothing else to write.

## why it can be done at all

two kinds of change have a way back whatever the machine does with its numbers. a register may be changed by what the register itself does not say: `v[i] += e` is undone by `v[i] -= e` as long as `e` does not read `v[i]`. and two registers may change places. every statement of the language is one of these, or a way of saying where, how often and when.

so a law that would lose something is a law that breaks a rule you can read off its text, and it is refused where it stands.

```
examples/refused.lean:22:27: error: this law would lose something
  w->v[0] = (int32_t)((uint32_t)w->v[0] + (uint32_t)((w->v[0] * 3)));  v is changed by what v itself says, and nothing could bring it back
```

one theorem, [`returns`](../src/glean/step.lean), stands for every law that is not refused. it does not ask what an expression is worth, only what it reads. it holds for the machine's own arithmetic, wherever a division rounds and wherever a product goes round.

## what may be said

| | |
| :--- | :--- |
| `a[i] += e` `a[i] -= e` `a[i] ^= e` `turn a[i]` | a change by what `a[i]` does not say. `turn` is a change of sign |
| `a[i] <-> b[j]` | the two change places |
| `trade a[i] by m, b[j] by n` | `a[i] mod m` and `b[j] mod n` change places |
| `each x < n { … }` `when c { … }` `let x = e` | how often, whether, and a name for the rest of the block |
| `with look(…) { … }` | with the tables a look makes |
| `once a[i] when c { … }` | the first time `c` holds, the stamp `a[i]` is struck and the block is done |
| `borrow a[3] { … }` | room that is empty before and empty afterwards |
| `do law` `do law with a = b, b = a` | another law, or the same one said of other registers |
| `undo law` | the same from its end |

**registers** hold `i8` to `u64`, or the numbers `lo ..< hi`, and go round at the end of them. with sizes, `x[i < 4096, c < 3]`, glean lays out the memory. with `is "…"` a register stands where your own c keeps it.

**a look** is c. it reads what it is handed and makes tables, and it may be as large as a solver and as fast as you can write it. it changes no register. the law says what it hands over, and is refused if a part of the step that stands on a look changes what the look was handed: on the way back it would see another world.

**friction** is `trade`. `trade v by 8, heat by 7` takes an eighth of a pace. what it takes is the remainder, the remainder goes to the heat, and the heat gives one back. two whole numbers go in and two come out. nothing is rounded away, so what has slowed down speeds up again on the way back, by the same steps.

**a stamp** is for what happens once: a grain strikes, a flake breaks off. `met[i] : i32 struck at t from -1` says -1 until `once met[i] when c { … }` strikes it with the clock. on the way back the stamp says that this is the moment, and `c` is not asked again. a look that is handed a stamp its own part strikes sees it as it was before.

**a decision** that changes what it was made from is written down, used, and taken back by a second look from the other side. [smoke's ash](https://git.colony.technology/aquariuslab/demos) breaks from the rod this way:

```lean
borrow cut[1] {
  with breaks(t) { cut[0] += broken() }       -- where does it break? seen before
  when cut[0] { … }                           -- it breaks
  with broke_at(t) { cut[0] -= broken() }     -- where did it break? seen after
}
```

**a life.** friction makes heat, and heat takes room. a law that rubs for ever in one place would need a register without end. `undo` gives the room back: live it, keep what came of it, and undo the living.

```lean
law thrown of lives "lives *w, int32_t n" {
  each i < 64 { v[i] += pace(i, n) }
  do flight                          -- 200 dates with friction in every one
  each i < 64 { far[i] += x[i] }     -- what came of it
  undo flight                        -- the heat goes back into the pace it came from
  each i < 64 { v[i] -= pace(i, n) }
}
```

2,000 throws and their way back run in the registers of one. the surf of [beach](https://beach.aquariuslab.org) breaks this way: every wave is lived once on the sand, and undone out at sea while the next one breaks.

## what is left to the run

the theorem asks four things of the numbers: what two registers trade is counted in ones and fits, a stamp is struck by a moment it can hold and does not hold yet, what was borrowed is empty again, and a look sees afterwards what it saw before. where a law undoes another, a strike is undone only where there was a reason for it. compile with `-DGLEAN_TRUE` and the printed c looks at every one of them and counts. smoke answers 17,312,400 of these questions in 1,200 dates out and back, and none of them wrongly.

## the eight phases

[leanonme](https://git.colony.technology/leanonme) sets the order in which a kernel is made: model, proof, three native builds, retire, positive, witness. a law goes through all of them without a step you could forget. [`tools/law.py`](../tools/law.py) runs them over a folder.

| phase | in a law |
| :--- | :--- |
| model | the law is the model. the c is printed from it |
| proof | `loses_nothing`, decided by the kernel, and `returns` |
| native 1 to 3 | the printed c at `-O3`, at `-O0` and with `-DGLEAN_TRUE` |
| retire | there is no way back written by hand to retire |
| positive | three builds on one digest far out, and every byte back |
| witness | the count of what the theorem asked and how much of it was wrong |
