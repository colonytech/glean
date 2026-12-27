import Lean
import glean.protocol

/-!
# how a step is written, and how it is said in c

`world` names the registers a law is about, the tables it finds and the looks it may ask. `law` writes a law, once and forward. a
law that would lose anything is refused where it stands, in words. what is not refused is a theorem, and it is printed as c for the
way out and for the way back.
-/

namespace glean

/-! ### the world -/

structure Table where
  name : String
  index : List String
  place : String
  all : String                                         -- the whole of it, for the count of what a look saw
deriving Repr, Inhabited
structure Look where
  name : String
  index : List String
  call : String
  reads : List String
  makes : List String
deriving Repr, Inhabited
/-- what is worked out from numbers alone: it holds nothing, so it loses nothing, and it is written here like everything else -/
structure Fn where
  name : String
  args : List String
  body : Ex
deriving Repr, Inhabited
structure Place where
  name : String
  regs : Layout                                          -- with the sizes, where glean lays the memory out
  tables : List Table
  looks : List Look
  fns : List Fn
  closed : Bool                                        -- all of it is written here: no table, no look, no place and no call that glean did not print
  nested : Bool := false                                 -- closed cursor with a fixed boundary
  counts : List (List Int) := []                         -- how many of each register there are, in the order they are written
  ports : List (String × String) := []                   -- the registers that stand on a port of the machine, each with its port
deriving Repr, Inhabited
def Place.decl (p : Place) : Decl := p.regs.map (·.1)
/-- a wire: it is nothing before it is borrowed and nothing after, so it is laid where it is borrowed and nowhere else -/
def Place.lent (p : Place) : List String := (p.regs.filter fun (r, n) => n = [] && r.place == r.name ++ String.join (r.index.map (s!"[${·}]"))).map (·.1.name)
/-- the registers of the nest, in the order they are written: one address each and no extent. a cursor reaches them and does not hold
them, and so does a closed world that is laid -/
def Place.nests (p : Place) : List String := if p.closed then (p.regs.filter fun (r, n) => n == [] && r.place.startsWith "(*glean_nest_put(").map (·.1.name) else []
/-- the number a register of the nest is known by: its name, folded. a register of that name is the same register in every world that reaches the same nest -/
def nestName (s : String) : Nat := s.foldl (fun h c => ((h ^^^ c.toNat) * 1099511628211) % 18446744073709551616) 14695981039346656037
/-- how a register is read: where it is laid, or through the cursor where it is of the nest -/
def Place.read (p : Place) (r : Reg) : String :=
  match p.nests.contains r.name, r.index with
  | true, [x] => s!"(({r.type})glean_nest_get(w, UINT64_C({nestName r.name}), (uint64_t)(${x})))"
  | _, _ => r.place
def Place.look (p : Place) (f : String) : Look := (p.looks.find? (·.name == f)).getD ⟨f, [], f ++ "?", [], []⟩
def St.with (p : Place) (f : String) (args : List Ex) (s : St) : St := .given f args (p.look f).reads (p.look f).makes s

/-! ### a question asked with a program

the part brings the distinction into reach. the answer may read any of it and writes elsewhere. the compiler takes the part
back. in a nested world the part can use the cursor itself. where a wire is lent, it is borrowed for just this question. -/

structure Question where
  braid : St
  answer : St
  wire : Option (String × Nat)

/-- one forward part, its reading, and the inverse the kernel makes of that very part -/
def Question.body (q : Question) : St := .seq q.braid (.seq q.answer q.braid.back)
def Question.step (q : Question) : St :=
  match q.wire with | none => q.body | some (a, n) => .lend a n q.body
def Question.named (g : String → String) (q : Question) : Question :=
  ⟨q.braid.named g, q.answer.named g, q.wire.map fun (a, n) => (g a, n)⟩
def Question.kept (q : Question) (D : Decl) : List String :=
  marks D [q.braid] ++ q.wire.toList.map Prod.fst
def Question.separate (q : Question) (D : Decl) : Bool := apart q.answer.writes (q.kept D)

/-- every register outside the answer is restored, including the workspace and every input -/
theorem Question.restores (q : Question) (D : Decl) (L : Looks) (r : Names) (t : Tables) (w : World)
    (ok : q.braid.ok D = true) (sep : q.separate D = true) (fits : D.fits w) (snd : q.body.sound D L r t w)
    (a : String) (out : a ∉ q.answer.writes) : q.step.run D L r t w a = w a := by
  have dis : apart q.answer.writes (marks D [q.braid]) = true := by
    apply List.all_eq_true.mpr
    intro b m
    have hh : b ∉ marks D [q.braid] := fun h => apart_not sep (List.mem_append.mpr (Or.inl h)) m
    simp [hh]
  have h := strung_core D L a [q.braid] [q.answer] (by simpa using ok)
    (by simp [dis, out]) r t w fits (by simpa [sounds, body, St.sound] using snd)
  unfold step
  split <;> exact h

/-- the inverse leaves each answer register exactly as the reading made it -/
theorem Question.retains (q : Question) (D : Decl) (L : Looks) (r : Names) (t : Tables) (w : World)
    (sep : q.separate D = true) (a : String) (out : a ∈ q.answer.writes) :
    q.step.run D L r t w a = q.answer.run D L r t (q.braid.run D L r t w) a := by
  have outside : a ∉ q.braid.back.writes := fun h => apart_not sep
    (by simp [kept, marks, (writes_back _ _).mp h]) out
  have h := run_keeps D L a q.braid.back outside r t (q.answer.run D L r t (q.braid.run D L r t w))
  unfold step
  split <;> exact h

#print axioms Question.restores
#print axioms Question.retains

/-- how many: a number worked out from numbers alone -/
partial def Ex.count : Ex → Int
  | .num n => n
  | .seen "+" [a, b] => a.count + b.count | .seen "-" [a, b] => a.count - b.count | .seen "*" [a, b] => a.count * b.count
  | .seen "/" [a, b] => a.count / b.count | .seen "%" [a, b] => a.count % b.count
  | .seen "<<" [a, b] => a.count * 2 ^ b.count.toNat | .seen ">>" [a, b] => a.count / 2 ^ b.count.toNat
  | .seen "-" [a] => - a.count
  | _ => 0

def machine : String → Option (Ring × String)
  | "i8" => some (⟨-2 ^ 7, 2 ^ 8⟩, "int8_t") | "i16" => some (⟨-2 ^ 15, 2 ^ 16⟩, "int16_t") | "i32" => some (⟨-2 ^ 31, 2 ^ 32⟩, "int32_t") | "i64" => some (⟨-2 ^ 63, 2 ^ 64⟩, "int64_t")
  | "u8" => some (⟨0, 2 ^ 8⟩, "uint8_t") | "u16" => some (⟨0, 2 ^ 16⟩, "uint16_t") | "u32" => some (⟨0, 2 ^ 32⟩, "uint32_t") | "u64" => some (⟨0, 2 ^ 64⟩, "uint64_t") | _ => none

/-! ### in glean -/

def ops : List String := ["*", "/", "%", "+", "-", "<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||"]
mutual
/-- a number as a program writes it -/
partial def Ex.said : Ex → String
  | .num n => toString n | .var x => x
  | .at a i => s!"{a}[{", ".intercalate (i.map Ex.said)}]"
  | .seen f [a] => if f == "-" || f == "!" || f == "~" then s!"{f}{a.inner}" else s!"{f}({a.said})"
  | .seen "?" [c, a, b] => s!"{c.inner} ? {a.inner} : {b.inner}"
  | .seen f [a, b] => if ops.contains f then s!"{a.inner} {f} {b.inner}" else s!"{f}({a.said}, {b.said})"
  | .seen f i => s!"{f}({", ".intercalate (i.map Ex.said)})"
/-- and where it stands inside another, between brackets if it is made of two -/
partial def Ex.inner : Ex → String
  | .seen f i => if (ops.contains f && i.length == 2) || f == "?" then s!"({(Ex.seen f i).said})" else (Ex.seen f i).said
  | e => e.said
end
/-- a change as a program writes it -/
def Act.said (o : Act) (a : String) (i : List Ex) (e : Ex) : String :=
  let at_ := s!"{a}[{", ".intercalate (i.map Ex.said)}]"
  match o with | .add => s!"{at_} += {e.said}" | .sub => s!"{at_} -= {e.said}" | .flip => s!"{at_} ^= {e.said}" | .turn => s!"turn {at_}"
/-- the type of a register as a program writes it -/
def typeSaid : String → String
  | "int8_t" => "i8" | "int16_t" => "i16" | "int32_t" => "i32" | "int64_t" => "i64"
  | "uint8_t" => "u8" | "uint16_t" => "u16" | "uint32_t" => "u32" | "uint64_t" => "u64" | c => c

/-! ### in c -/

/-- for numbers with thirty-two bits after the point: their product, their quotient, a root, a logarithm, the long side of a corner and the root of a product, exact and printed here.
for numbers the way a machine holds them, a single as its thirty-two bits with the sign carried up and a double as its sixty-four: a sum, a difference, a product, a quotient,
what is left, which of two is more, a product and a sum made at once, a root, and each kind made from another. each is the one answer the standard names.
for a whole number of sixty-four bits: a sum, a difference and a product carried around at the ends, and its bits moved up or down with nothing brought in -/
def exact : List (String × Nat) := [("mulq", 2), ("divq", 2), ("sqrtq", 1), ("log2q", 1), ("hypq", 2), ("rootq", 2),
  ("addf", 2), ("subf", 2), ("mulf", 2), ("divf", 2), ("remf", 2), ("cmpf", 2), ("fmaf", 3), ("addd", 2), ("subd", 2), ("muld", 2), ("divd", 2), ("remd", 2), ("cmpd", 2), ("fmad", 3),
  ("sqrtd", 1), ("ftod", 1), ("dtof", 1), ("itof", 1), ("ltof", 1), ("itod", 1), ("ltod", 1), ("ftoi", 1), ("ftol", 1), ("dtoi", 1), ("dtol", 1),
  ("addl", 2), ("subl", 2), ("mull", 2), ("shll", 2), ("shrl", 2)]
/-- `$b` in a place is the b it is asked for -/
def fill (f : String) (names vals : List String) : String :=
  ((names.zip vals).mergeSort (fun a b => a.1.length ≥ b.1.length)).foldl (fun s (n, v) => s.replace s!"${n}" v) f
abbrev Said := List (String × String)
def saying (p : Place) (f : String) (i : List String) : String :=
  match f, i with
  | "-", [a] | "!", [a] | "~", [a] => s!"({f}{a})" | "?", [c, a, b] => s!"({c} ? {a} : {b})"
  | _, _ => match ops.contains f, i with
    | true, [a, b] => s!"({a} {f} {b})"
    | false, _ => if exact.contains (f, i.length) && !p.fns.any (·.name == f) then s!"glean_{f}({", ".intercalate i})" else
      match p.tables.find? (·.name == f) with | some t => fill t.place t.index i | none => s!"{f}({", ".intercalate i})"
    | _, _ => match p.tables.find? (·.name == f) with | some t => fill t.place t.index i | none => s!"{f}({", ".intercalate i})"
/-- the words the printed form keeps for itself inside a law: the world, the ends of its loops, what it calls its own, and the
words of c -/
def cWords : List String := ["w", "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float", "for", "goto",
  "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while"]
/-- the name a number is printed by. a program may give a number any name. one that the printed form keeps for itself is printed
with a stroke after it, and so is one that is such a name with strokes after it, so no two names are printed as one -/
def cname (x : String) : String :=
  let base := String.ofList (x.toList.reverse.dropWhile (· == '_')).reverse
  if cWords.contains base || base.startsWith "glean_" || base.startsWith "GLEAN_" || (base.startsWith "end" && base.length > 3 && (base.drop 3).all Char.isDigit) then x ++ "_" else x
/-- whether c reads a number as a truth: a comparison, a not, or two truths met by && or || -/
def Ex.truth : Ex → Bool
  | .seen f [_, _] => ["<", "<=", ">", ">=", "==", "!=", "&&", "||"].contains f | .seen "!" [_] => true | _ => false
mutual
def Ex.c (p : Place) (n : Said) : Ex → String
  | .num k =>
    if k < 0 then s!"({k})"
    else if k < 2147483648 then toString k
    else if k < 9223372036854775808 then s!"INT64_C({k})"
    else s!"UINT64_C({k})"
  | .var x => (n.lookup x).getD (cname x) | .at a i => let r := p.decl.reg a; fill (p.read r) r.index (cs p n i)
  -- two truths met by & or | are met as the numbers 1 and 0 they are: a compiler that asks whether && was meant is told
  | .seen f i => if (f == "&" || f == "|") && i.all Ex.truth then saying p f ((cs p n i).map fun s => s!"(int32_t){s}") else saying p f (cs p n i)
def cs (p : Place) (n : Said) : List Ex → List String
  | [] => [] | e :: l => e.c p n :: cs p n l
end

def bits (r : Reg) : Bool := r.ring.m == (2 ^ r.ring.m.toNat.log2 : Nat)
def whole (r : Reg) : Bool := match ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"].filterMap machine |>.find? (·.2 == r.type) with | some (t, _) => t == r.ring | none => false
/-- a change of a register as the machine makes it: the numbers go round where the register does -/
def Reg.change (r : Reg) (o : Act) (at_ e : String) : String :=
  let u := if r.type == "int64_t" || r.type == "uint64_t" then "uint64_t" else "uint32_t"
  let v := match o with | .add => s!"({u}){at_} + ({u})({e})" | .sub => s!"({u}){at_} - ({u})({e})" | .flip => s!"({u}){at_} ^ ({u})({e})" | .turn => s!"0u - ({u}){at_}"
  if whole r then s!"{at_} = ({r.type})({v});"
  else if bits r && r.ring.lo == 0 then s!"{at_} = ({r.type})(({v}) & {r.ring.m - 1}u);"
  else match o with
    | .turn => s!"{at_} = ({r.type})glean_round(0, -{at_}, {r.ring.lo}, {r.ring.m});"
    | .flip => s!"{at_} = ({r.type})({r.ring.lo} + (int64_t)((uint64_t)((int64_t){at_} - ({r.ring.lo})) ^ (uint64_t)glean_rest((int64_t)({e}), {r.ring.m})));"
    | _ => s!"glean_true((int64_t)({e}) == (int32_t)({e})); {at_} = ({r.type})glean_round({at_}, {if o == .sub then "-" else ""}({e}), {r.ring.lo}, {r.ring.m});"

/-- without the brackets that stand round all of it -/
def bare (s : String) : String :=
  let l := s.toList
  let rec go (d : Nat) : List Char → Bool
    | [] => false | [')'] => d == 1 | '(' :: r => go (d + 1) r | ')' :: r => d > 1 && go (d - 1) r | _ :: r => d > 0 && go d r
  if l.head? == some '(' && go 0 l then String.ofList (l.drop 1).dropLast else s

def Look.c (l : Look) (args : List String) : String := fill l.call l.index (args.map bare) ++ ";"
/-- what the name of an each is kept in: thirty-two bits where its bound has thirty-two with a sign, and sixty-four otherwise -/
def counts (bound : String) : String := s!"__typeof__(_Generic(+({bound}), int32_t: (int32_t)0, default: (int64_t)0))"
def St.c (p : Place) (names : Said) (d : String) (k : Nat) : St → String
  | .skip => ""
  | .act o a i e => let r := p.decl.reg a; s!"{d}{r.change o (fill r.place r.index (cs p names i)) (e.c p names)}\n"
  | .swap a i b j => let r := p.decl.reg a; let q := p.decl.reg b; s!"{d}GLEAN_SWAP({r.type}, {fill r.place r.index (cs p names i)}, {fill q.place q.index (cs p names j)});\n"
  | .trade a i m b j o => let r := p.decl.reg a; let q := p.decl.reg b
      s!"{d}GLEAN_TRADE({r.type}, {fill r.place r.index (cs p names i)}, {m.c p names}, {q.type}, {fill q.place q.index (cs p names j)}, {o.c p names});\n"
  | .seq s t => s.c p names d k ++ t.c p names d k
  | .when c s => s!"{d}if ({bare (c.c p names)}) \{\n{s.c p names (d ++ "    ") k}{d}}\n"
  | .let x e s => s!"{d}\{\n{d}    const __auto_type {cname x} = {e.c p names};\n{s.c p names (d ++ "    ") k}{d}}\n"
  | .each true x e s => s!"{d}for ({counts (e.c p names)} {cname x} = 0, end{k} = ({e.c p names}); {cname x} < end{k}; {cname x}++) \{\n{s.c p names (d ++ "    ") (k + 1)}{d}}\n"
  | .each false x e s => s!"{d}for ({counts (e.c p names)} {cname x} = ({e.c p names}); {cname x}-- > 0;) \{\n{s.c p names (d ++ "    ") (k + 1)}{d}}\n"
  | .once out a i c s =>
      let r := p.decl.reg a; let at_ := fill r.place r.index (cs p names i); let z := p.decl.before a
      let now := match r.clock with | some (_, e) => e.c p (r.index.zip (cs p names i) ++ names) | none => "0"
      if out then s!"{d}\{\n{d}    const int64_t now{k} = {now};\n{d}    glean_true(now{k} != {z} && ({r.type})now{k} == now{k} && {at_} != now{k});\n{d}    if ({at_} == {z} && {c.c p names}) \{\n{d}        {at_} = ({r.type})now{k};\n{s.c p names (d ++ "        ") (k + 1)}{d}    }\n{d}}\n"
      else s!"{d}if ({at_} == ({r.type})({now})) \{\n{s.c p names (d ++ "    ") (k + 1)}{d}    {at_} = {z};\n{d}    glean_true({c.c p names});\n{d}} else glean_true(!({at_} == {z} && {c.c p names}));\n"
  | .given f l _ ts s =>
      let call := (p.look f).c (cs p names l)
      let sum := " + ".intercalate (ts.filterMap fun t => (p.tables.find? (·.name == t)).bind fun t => if t.all == "" then none else some s!"glean_sum(&{t.all}, sizeof({t.all}))")
      let body := s.c p names (d ++ "    ") (k + 1)
      if sum == "" then s!"{d}\{\n{d}    {call}\n{body}{d}}\n"
      else s!"{d}\{\n{d}    {call}\n#ifdef GLEAN_TRUE\n{d}    const uint64_t saw{k} = {sum};\n#endif\n{body}#ifdef GLEAN_TRUE\n{d}    {call}\n{d}    glean_true(saw{k} == {sum});\n#endif\n{d}}\n"
  | .lend a n s => let r := p.decl.reg a
      -- a strung borrowing gives back what it was lent as nothing by its form (`strung_nothing`), and its run is asked nothing
      let asks := if s.strung p.decl a then "" else String.join ((List.range n).map fun j => s!"{d}    glean_true({a}[{j}] == 0);\n")
      s!"{d}\{\n{d}    {r.type} {a}[{n}] = \{ 0 };\n{s.c p names (d ++ "    ") k}{asks}{d}}\n"
/-- a step, out and back -/
def St.print (s : St) (p : Place) (name args : String) : String :=
  s!"static void {name}({args}) \{\n{s.c p [] "    " 0}}\nstatic void {name}_back({args}) \{\n{s.back.c p [] "    " 0}}\n"

mutual
def Ex.calls : Ex → List String | .num _ | .var _ => [] | .at _ i => callss i | .seen f i => f :: callss i
def callss : List Ex → List String | [] => [] | e :: l => e.calls ++ callss l
end
def Fn.c (p : Place) (f : Fn) : String :=
  s!"static inline __attribute__((unused)) int64_t {f.name}({if f.args.isEmpty then "void" else ", ".intercalate (f.args.map fun a => s!"int64_t {cname a}")}) \{ return {bare (f.body.c p [])}; }\n"
/-- a fn that one written before it asks is named ahead of them all, so that the c knows it where it is asked. a fn that only asks
itself, or is asked only by those written after it, is known where it is asked already, and nothing is said ahead for it -/
def aheads : List Fn → List Fn → String
  | _, [] => ""
  | before, f :: rest =>
    (if before.any (fun g => g.body.calls.contains f.name)
     then s!"static inline __attribute__((unused)) int64_t {f.name}({if f.args.isEmpty then "void" else ", ".intercalate (f.args.map fun a => s!"int64_t {cname a}")});\n" else "")
    ++ aheads (before ++ [f]) rest
/-- the bytes of a world, as c counts them -/
def Place.bytes (p : Place) : String := " + ".intercalate ((p.regs.filter (·.2 ≠ [])).map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))
/-- the memory of a world that glean lays out itself: every byte of it belongs to a register -/
def Place.print (p : Place) : String :=
  let own := p.regs.filter (·.2 ≠ [])
  aheads [] p.fns ++ String.join (p.fns.map (Fn.c p)) ++ if own.isEmpty then "" else
    s!"typedef struct {p.name} \{\n" ++ String.join (own.map fun (r, n) => s!"    {r.type} {r.name}{String.join (n.map fun k => s!"[{k}]")};\n") ++ s!"} {p.name};\n_Static_assert(sizeof({p.name}) == {" + ".intercalate (own.map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))}, \"every byte is a register's\");\n"

def head : String := "#ifndef GLEAN_SAID
#define GLEAN_SAID
#include <stddef.h>
#include <stdint.h>
/* with GLEAN_TRUE every number the theorem asks for is looked at, and at the end it says how many were not so */
#ifdef GLEAN_TRUE
#include <stdio.h>
static int64_t glean_asked, glean_wrong;
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
static __attribute__((destructor)) void glean_says(void) { fprintf(stderr, \"%lld numbers were asked for and %lld of them were wrong\\n\", (long long)glean_asked, (long long)glean_wrong); }
static inline __attribute__((unused)) uint64_t glean_sum(const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p; uint64_t h = 1469598103934665603u;
    for (size_t i = 0; i < n; i++) h = (h ^ b[i]) * 1099511628211u;
    return h;
}
#else
#define glean_true(c) ((void)0)
#endif
/* v + e in the m numbers from lo on, for a v that is one of them */
static inline __attribute__((unused)) int32_t glean_round(int32_t v, int32_t e, int32_t lo, int32_t m) {
    v += e % m; v -= m & -(v >= lo + m); v += m & -(v < lo);
    return v;
}
static inline __attribute__((unused)) int64_t glean_rest(int64_t a, int64_t m) { const int64_t r = a % m; return r < 0 ? r + m : r; }
/* numbers with thirty-two bits after the point. the product and the quotient are worked out on twice the width, so nothing is rounded but the last bit */
static inline __attribute__((unused)) int64_t glean_mulq(int64_t a, int64_t b) { return (int64_t)(((__int128)a * b) >> 32); }
static inline __attribute__((unused)) uint64_t glean_div128(uint64_t hi, uint64_t lo, uint64_t d) {
#if defined(__x86_64__)
    uint64_t q, r; __asm__(\"divq %4\" : \"=a\"(q), \"=d\"(r) : \"a\"(lo), \"d\"(hi), \"r\"(d) : \"cc\"); (void)r; return q;
#else
    return (uint64_t)((((unsigned __int128)hi << 64) | lo) / d);
#endif
}
static inline __attribute__((unused)) int64_t glean_divq(int64_t a, int64_t b) {
    const uint64_t ua = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, ub = b < 0 ? 0 - (uint64_t)b : (uint64_t)b, most = UINT64_MAX >> 1;
    if (b == 0) return 0;
    uint64_t q = (ua >> 32) >= ub ? most : glean_div128(ua >> 32, ua << 32, ub);
    if (q > most) q = most;
    return (a < 0) != (b < 0) ? -(int64_t)q : (int64_t)q;
}
/* the largest number whose square is not more than n, for n under 2^126. the machine is asked for a first guess and no more:
   the guess is brought home on whole numbers, so the answer is the same on every machine */
static inline __attribute__((unused)) uint64_t glean_root128(unsigned __int128 n) {
    const uint64_t hi = (uint64_t)(n >> 64);
    int s = hi ? 64 - __builtin_clzll(hi) : 0;
    if (n == 0) return 0;
    s += s & 1;
    uint64_t r = (uint64_t)__builtin_sqrt((double)(uint64_t)(n >> s)) << (s / 2);
    if (r == 0) r = 1;
    if (s && hi < r) r = (r + glean_div128(hi, (uint64_t)n, r)) / 2;
    while ((unsigned __int128)r * r > n) r--;
    while ((unsigned __int128)(r + 1) * (r + 1) <= n) r++;
    return r;
}
static inline __attribute__((unused)) int64_t glean_sqrtq(int64_t a) { return a <= 0 ? 0 : (int64_t)glean_root128((unsigned __int128)(uint64_t)a << 32); }
/* the long side of a corner, and the root of a product: both squares are kept whole on twice the width, so small numbers lose nothing */
static inline __attribute__((unused)) int64_t glean_hypq(int64_t a, int64_t b) {
    const uint64_t x = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, y = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    if ((x | y) >> 62) return (int64_t)glean_root128((unsigned __int128)(x >> 1) * (x >> 1) + (unsigned __int128)(y >> 1) * (y >> 1)) * 2;
    return (int64_t)glean_root128((unsigned __int128)x * x + (unsigned __int128)y * y);
}
static inline __attribute__((unused)) int64_t glean_rootq(int64_t a, int64_t b) {
    if (a == 0 || b == 0 || (a < 0) != (b < 0)) return 0;
    return (int64_t)glean_root128((unsigned __int128)(a < 0 ? 0 - (uint64_t)a : (uint64_t)a) * (b < 0 ? 0 - (uint64_t)b : (uint64_t)b));
}
static inline __attribute__((unused)) int64_t glean_log2q(int64_t a) {
    if (a <= 0) return -(INT64_C(64) << 32);
    const int e = 63 - __builtin_clzll((uint64_t)a);
    int64_t r = (int64_t)(e - 32) * (INT64_C(1) << 32);
    uint64_t m = e >= 32 ? (uint64_t)a >> (e - 32) : (uint64_t)a << (32 - e);
    for (int i = 31; i >= 12; i--) { m = (uint64_t)(((unsigned __int128)m * m) >> 32); if (m >= (UINT64_C(2) << 32)) { m >>= 1; r |= INT64_C(1) << i; } }
    return r;
}
/* numbers the way a machine holds them. a single is its thirty-two bits with the sign carried up, a double is its sixty-four, and what
   is no number has one pattern. each word is the one answer the standard names, so any two machines say the same */
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC optimize(\"fp-contract=off\")
#endif
static inline __attribute__((unused)) float glean_f(int64_t a) { union { uint32_t u; float f; } c; c.u = (uint32_t)a; return c.f; }
static inline __attribute__((unused)) double glean_d(int64_t a) { union { uint64_t u; double f; } c; c.u = (uint64_t)a; return c.f; }
static inline __attribute__((unused)) int64_t glean_fb(float f) { union { uint32_t u; float f; } c; c.f = f; return f != f ? INT64_C(0x7fc00000) : (int64_t)(int32_t)c.u; }
static inline __attribute__((unused)) int64_t glean_db(double f) { union { uint64_t u; double f; } c; c.f = f; return f != f ? INT64_C(0x7ff8000000000000) : (int64_t)c.u; }
#define GLEAN_FLOAT(n, T, get, e) static inline __attribute__((unused)) int64_t glean_##n(int64_t a, int64_t b) { const T x = get(a), y = get(b); return e; }
GLEAN_FLOAT(addf, float, glean_f, glean_fb(x + y)) GLEAN_FLOAT(subf, float, glean_f, glean_fb(x - y)) GLEAN_FLOAT(mulf, float, glean_f, glean_fb(x * y)) GLEAN_FLOAT(divf, float, glean_f, glean_fb(x / y))
GLEAN_FLOAT(remf, float, glean_f, glean_fb(__builtin_fmodf(x, y))) GLEAN_FLOAT(cmpf, float, glean_f, x < y ? -1 : x > y ? 1 : x == y ? 0 : 2)
GLEAN_FLOAT(addd, double, glean_d, glean_db(x + y)) GLEAN_FLOAT(subd, double, glean_d, glean_db(x - y)) GLEAN_FLOAT(muld, double, glean_d, glean_db(x * y)) GLEAN_FLOAT(divd, double, glean_d, glean_db(x / y))
GLEAN_FLOAT(remd, double, glean_d, glean_db(__builtin_fmod(x, y))) GLEAN_FLOAT(cmpd, double, glean_d, x < y ? -1 : x > y ? 1 : x == y ? 0 : 2)
static inline __attribute__((unused)) int64_t glean_fmaf(int64_t a, int64_t b, int64_t c) { return glean_fb(__builtin_fmaf(glean_f(a), glean_f(b), glean_f(c))); }
static inline __attribute__((unused)) int64_t glean_fmad(int64_t a, int64_t b, int64_t c) { return glean_db(__builtin_fma(glean_d(a), glean_d(b), glean_d(c))); }
static inline __attribute__((unused)) int64_t glean_sqrtd(int64_t a) { return glean_db(__builtin_sqrt(glean_d(a))); }
static inline __attribute__((unused)) int64_t glean_ftod(int64_t a) { return glean_db((double)glean_f(a)); }
static inline __attribute__((unused)) int64_t glean_dtof(int64_t a) { return glean_fb((float)glean_d(a)); }
static inline __attribute__((unused)) int64_t glean_itof(int64_t a) { return glean_fb((float)(int32_t)a); }
static inline __attribute__((unused)) int64_t glean_ltof(int64_t a) { return glean_fb((float)a); }
static inline __attribute__((unused)) int64_t glean_itod(int64_t a) { return glean_db((double)(int32_t)a); }
static inline __attribute__((unused)) int64_t glean_ltod(int64_t a) { return glean_db((double)a); }
/* a whole number from one with a fraction: toward nothing, held at both ends, and nothing for what is no number */
static inline __attribute__((unused)) int64_t glean_ftoi(int64_t a) { const float x = glean_f(a); return x != x ? 0 : x >= 2147483648.0f ? INT32_MAX : x <= -2147483648.0f ? INT32_MIN : (int32_t)x; }
static inline __attribute__((unused)) int64_t glean_ftol(int64_t a) { const float x = glean_f(a); return x != x ? 0 : x >= 9223372036854775808.0f ? INT64_MAX : x <= -9223372036854775808.0f ? INT64_MIN : (int64_t)x; }
static inline __attribute__((unused)) int64_t glean_dtoi(int64_t a) { const double x = glean_d(a); return x != x ? 0 : x >= 2147483648.0 ? INT32_MAX : x <= -2147483648.0 ? INT32_MIN : (int32_t)x; }
static inline __attribute__((unused)) int64_t glean_dtol(int64_t a) { const double x = glean_d(a); return x != x ? 0 : x >= 9223372036854775808.0 ? INT64_MAX : x <= -9223372036854775808.0 ? INT64_MIN : (int64_t)x; }
/* a whole number of sixty-four bits, carried around at the ends: a sum, a difference, a product, and its bits moved up or down with nothing brought in */
static inline __attribute__((unused)) int64_t glean_addl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
static inline __attribute__((unused)) int64_t glean_subl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
static inline __attribute__((unused)) int64_t glean_mull(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
static inline __attribute__((unused)) int64_t glean_shll(int64_t a, int64_t s) { return (int64_t)((uint64_t)a << (s & 63)); }
static inline __attribute__((unused)) int64_t glean_shrl(int64_t a, int64_t s) { return (int64_t)((uint64_t)a >> (s & 63)); }
#define GLEAN_SWAP(T, a, b) do { const T s_ = (a); (a) = (b); (b) = s_; } while (0)
/* a mod m and b mod n change places */
#define GLEAN_TRADE(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t p_, q_; \\
    glean_true(m_ > 0 && n_ > 0); \\
    const int64_t r_ = glean_rest(a_, m_), s_ = glean_rest(b_, n_); \\
    glean_true(!__builtin_mul_overflow((a_ - r_) / m_, n_, &p_) && !__builtin_add_overflow(p_, s_, &p_) && p_ == (A)p_); \\
    glean_true(!__builtin_mul_overflow((b_ - s_) / n_, m_, &q_) && !__builtin_add_overflow(q_, r_, &q_) && q_ == (B)q_); \\
    p_ = (a_ - r_) / m_ * n_ + s_; q_ = (b_ - s_) / n_ * m_ + r_; \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#endif
"

/-! ### why a step is refused -/

def meets (l m : List String) : Option String := l.find? m.contains

/-- check the answer in the world that runs it, after every renaming of a part -/
def Question.wrong (p : Place) (q : Question) : Option String := do
  if q.answer.writes.isEmpty then return "write the answer to a register"
  if let some a := meets q.answer.writes (q.kept p.decl) then
    return s!"the answer changes {a}. write it outside the part and its wire"
  if let some a := (marks p.decl [q.braid, q.answer]).find? (fun a => !p.decl.any (·.name == a)) then
    return s!"declare {a} in {p.name} before asking the question"
  if q.answer.writes.all p.lent.contains then return "keep an answer in a register of the world"
  if let some (a, n) := q.wire then
    if !p.lent.contains a then return s!"{a} needs a lent wire. use the part alone for a cursor"
    if n == 0 then return s!"borrow at least one place on {a}"
    if !q.body.strung p.decl a || !q.body.back.strung p.decl a then
      return s!"keep {a} clear for the return of the part"
  none

/-- what a part of a step does to what the look above it was handed -/
def St.stirs (D : Decl) (f : String) (R : List String) : St → Option String
  | .skip => none
  | .act _ a _ _ => one a | .swap a _ b _ | .trade a _ _ b _ _ => (one a).orElse fun _ => one b
  | .seq s t => (s.stirs D f R).orElse fun _ => t.stirs D f R | .when _ s | .lend _ _ s => s.stirs D f R
  | .let x _ s | .each _ x _ s => (s.stirs D f R).orElse fun _ => (R.find? fun b => (D.names b).contains x).map fun b => s!"{x} is named again under {f}, and the clock of {b} goes by the first {x}"
  | .once _ a _ _ s => (s.stirs D f R).orElse fun _ => clock a
  | .given _ _ _ ts s => (s.stirs D f R).orElse fun _ => (R.find? fun b => !apart (D.sees b) ts).map fun b => s!"the clock of {b} goes by a table that is made again under {f}"
where
  clock (a : String) : Option String := (R.find? fun b => (D.reads b).contains a).map fun b => s!"{f} is handed {b}, whose clock goes by {a}, and its part of the step changes {a}"
  one (a : String) : Option String := if R.contains a then some s!"{f} is handed {a}, and its part of the step changes {a}: on the way back it would see another world" else clock a
def St.loses (p : Place) : St → Option String
  | .skip => none
  | .act o a i e =>
      let r := p.decl.reg a; let line := o.said a i e
      if !(o.may r.ring) then some s!"{line}  {a} is not held in whole bits, so its bits can not be flipped"
      else if (readss i).contains a || !e.clear a i then some s!"{line}  {a} is changed by what {a} itself says, and nothing could bring it back"
      else none
  | .swap a i b j =>
      if (p.decl.reg a).ring ≠ (p.decl.reg b).ring then some s!"{a} and {b} do not hold the same numbers, so they can not change places"
      else if let some x := meets [a, b] (readss i ++ readss j) then some s!"where {a} and {b} stand is found by reading {x}, and the way back could not find them" else none
  | .trade a i m b j n =>
      if a == b then some s!"{a} can not trade with itself"
      else if let some x := meets [a, b] (readss i ++ readss j ++ m.reads ++ n.reads) then some s!"{a} and {b} trade by what {x} says, and {x} is one of them" else none
  | .seq s t => (s.loses p).orElse fun _ => t.loses p | .lend _ _ s => s.loses p
  | .when c s => (s.loses p).orElse fun _ => (meets s.writes c.reads).map fun x => s!"when {c.said}: {x} is changed inside, so the way back could not tell whether it was so"
  | .let x e s => (s.loses p).orElse fun _ => (meets s.writes e.reads).map fun y => s!"let {x} = {e.said}: {y} is changed inside, so the way back would find another {x}"
  | .each _ x n s => (s.loses p).orElse fun _ => (meets s.writes n.reads).map fun y => s!"each {x} < {n.said}: {y} is changed inside, so the way back would not know how many"
  | .once _ a i _ s => (s.loses p).orElse fun _ =>
      if !p.decl.clocked a then some s!"{a} has no clock, so it can not be struck"
      else if s.writes.contains a then some s!"{a} is struck and then changed"
      else if (readss i ++ p.decl.reads a).contains a then some s!"the clock of {a} reads {a}"
      else (meets s.writes (readss i ++ p.decl.reads a)).map fun y => s!"{y} is changed after {a} is struck by it, so the way back would not find the moment"
  | .given f l R ts s => (s.loses p).orElse fun _ =>
      if let some y := meets s.writes (readss l) then some s!"{f} is asked with {y}, which is changed before it is asked again"
      else if let some y := s.stirs p.decl f R then some y
      else if !(R.all fun b => apart (p.decl.sees b) ts) then some s!"a clock of what {f} is handed reads a table {f} makes" else none

/-! ### a closed world -/

def St.exs : St → List Ex
  | .skip => [] | .act _ _ i e => e :: i | .swap _ i _ j => i ++ j | .trade _ i m _ j n => m :: n :: i ++ j
  | .seq s t => s.exs ++ t.exs | .when c s => c :: s.exs | .let _ e s => e :: s.exs | .each _ _ n s => n :: s.exs
  | .once _ _ i c s => c :: i ++ s.exs | .given _ l _ _ s => l ++ s.exs | .lend _ _ s => s.exs
def St.asked : St → List String
  | .given f _ _ _ s => f :: s.asked | .seq s t => s.asked ++ t.asked
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .lend _ _ s => s.asked | _ => []
def written (p : Place) (f : String) : Bool := ops.contains f || ["-", "!", "~", "?"].contains f || p.fns.any (·.name == f) || p.tables.any (·.name == f) || exact.any (·.1 == f)
/-- how many times a step crosses a date on its rungs: one rung for every one the date is written with -/
def St.rungs : St → Nat
  | .each _ j (.num 63) (.when (.seen "&" [.seen ">>" [_, .var k], .num 1]) s) => (if j == k then 1 else 0) + s.rungs
  | .seq s t => s.rungs + t.rungs
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.rungs
  | _ => 0
/-- the borrowings in a step: what is borrowed, and the step that has the use of it -/
def St.lends : St → List (String × St)
  | .lend a _ s => (a, s) :: s.lends | .seq s t => s.lends ++ t.lends
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => s.lends | _ => []
/-- what a step calls that glean did not print -/
def Place.asks (p : Place) (s : St) : List String :=
  ((callss s.exs ++ callss (p.regs.filterMap fun (r, _) => r.clock.map (·.2)) ++ callss (p.fns.map (·.body))).filter (!written p ·)).eraseDups
/-- a byte of a closed world that would be no register's: a register that does not begin where its places can stand, or an end
that the widest place does not reach. registers are laid in the order they are written, and nothing is put between them -/
def Place.gap (p : Place) : Option String :=
  let rec go : List ((Reg × List String) × List Int) → Nat → Nat → Option String
    | [], here, most => if most != 0 && here % most != 0 then some s!"at the end of {p.name}" else none
    | ((r, n), c) :: l, here, most =>
      if n == [] then go l here most
      else if here % r.octets != 0 then some s!"before {r.name}"
      else go l (here + r.octets * (c.foldl (· * ·) 1).toNat) (max most r.octets)
  go (p.regs.zip p.counts) 0 0
/-- the ports of the machine: light goes out as liquidlight holds it, one word a pixel. sound goes out a band at a time. touch
comes in as softpoint's glass, sixteen points of four words, as it stands and, where a register says so, as it stood at the crossings
before. what comes in at a port is written by the port alone -/
def inPorts : List String := ["touch"]
def portNames : List String := ["light", "sound", "touch"]
/-- why a register can not stand on the port it names -/
def Place.port (p : Place) : Option String :=
  let laid (a : String) : Option (Reg × List Int) := ((p.regs.zip p.counts).find? (·.1.1.name == a)).map fun ((r, _), c) => (r, c)
  let rec go : List (String × String) → List String → Option String
    | [], _ => none
    | (a, port) :: l, seen =>
      if !portNames.contains port then some s!"{a} is on {port}, and the machine has no such port. its ports are light, sound and touch"
      else if !p.closed || p.nested then some s!"{a} is on {port}. a port is of a closed world, where every byte is laid"
      else if seen.contains port then some s!"{p.name} has two registers on {port}. one register stands on a port"
      else match laid a with
        | none => some s!"{a} is on {port}: it is laid here, as  name[places] : numbers on {port}"
        | some (r, c) =>
          let fits := match port with
            | "light" => c.length == 2 && r.type == "uint32_t" && whole r
            | "sound" => (c.length == 1 || c.length == 2) && (r.type == "int16_t" || r.type == "int32_t") && whole r
            | _ => (c == [16, 4] || (c.length == 3 && c.drop 1 == [16, 4] && c.headD 0 > 0)) && r.type == "int32_t" && whole r
          if fits then go l (port :: seen)
          else some (match port with
            | "light" => s!"{a} is on light: it is written  {a}[y < rows, x < columns] : u32  one word for each pixel"
            | "sound" => s!"{a} is on sound: it is written  {a}[k < places] : i16  or  {a}[k < places, c < channels] : i16"
            | _ => s!"{a} is on touch: it is written  {a}[f < 16, k < 4] : i32  sixteen points of four words, or  {a}[s < dates, f < 16, k < 4] : i32  as they stand and as they stood")
  go p.ports []
/-- why a world is not what it says it is -/
def Place.wrong (p : Place) : Option String :=
  if let some m := p.port then some m
  else if p.nested && (!p.closed || !cursorFits p.regs) then
    some s!"{p.name} needs a closed cursor of 1 to 4096 bytes with one or two places per register, and one address for a register of the nest"
  else match p.fns.find? (·.body.reads ≠ []) with
  | some f => some s!"{f.name} reads a register. a fn is worked out from numbers alone"
  | none =>
    if !p.closed then none
    else if !p.tables.isEmpty || !p.looks.isEmpty then some s!"{p.name} is closed: it has no tables and no looks. what a look found is a law, done and undone"
    else match p.regs.find? (fun (r, n) => n = [] && !p.lent.contains r.name && !p.nests.contains r.name) with
      | some (r, _) => some s!"{p.name} is closed: {r.name} is laid here, with how many of it there are, or it is lent"
      | none => ((((callss (p.fns.map (·.body))).filter (!written p ·)).head?).map fun f => s!"{p.name} is closed, and {f} is not written in glean. say it under fns").orElse fun _ =>
          (if !p.nested && !p.nests.isEmpty && !p.regs.any (·.2 ≠ []) then some s!"{p.name} reaches the nest and lays nothing. a closed world lays a register of its own" else none).orElse fun _ =>
          p.gap.map fun where_ => s!"there is a gap {where_}. every byte of a world is a register's"
mutual
/-- a wire asked for past the places that were borrowed -/
def Ex.past (B : List (String × Nat)) : Ex → Option String
  | .num _ | .var _ => none
  | .at a i => (match B.lookup a, i with | some n, [.num k] => if k < 0 || k ≥ n then some s!"{a}[{k}] is past the {n} that were borrowed" else none | _, _ => none).orElse fun _ => pasts B i
  | .seen _ i => pasts B i
def pasts (B : List (String × Nat)) : List Ex → Option String | [] => none | e :: l => (e.past B).orElse fun _ => pasts B l
end
/-- the wires a step touches while they are not borrowed, and the wires it asks for past what was borrowed -/
def St.loose (L : List String) (B : List (String × Nat)) : St → Option String
  | .skip => none
  | .act _ a i e => (bare (a :: readss i ++ e.reads)).orElse fun _ => pasts B (.at a i :: [e])
  | .swap a i b j => (bare (a :: b :: readss i ++ readss j)).orElse fun _ => pasts B [.at a i, .at b j]
  | .trade a i m b j n => (bare (a :: b :: readss i ++ readss j ++ m.reads ++ n.reads)).orElse fun _ => pasts B [.at a i, .at b j, m, n]
  | .seq s t => (s.loose L B).orElse fun _ => t.loose L B
  | .when c s => (bare c.reads).orElse fun _ => (c.past B).orElse fun _ => s.loose L B
  | .let _ e s => (bare e.reads).orElse fun _ => (e.past B).orElse fun _ => s.loose L B
  | .each _ _ n s => (bare n.reads).orElse fun _ => (n.past B).orElse fun _ => s.loose L B
  | .once _ a i c s => (bare (a :: readss i ++ c.reads)).orElse fun _ => (pasts B (.at a i :: [c])).orElse fun _ => s.loose L B
  | .given _ l _ _ s => (bare (readss l)).orElse fun _ => (pasts B l).orElse fun _ => s.loose L B
  | .lend a n s => s.loose (L.filter (· != a)) ((a, n) :: B)
where
  bare (l : List String) : Option String := (l.find? L.contains).map fun a => s!"{a} is lent: it is nothing before and nothing after, and here it is used without being borrowed"
/-- why a law is not of a closed world -/
def Place.shut (p : Place) (s : St) (named : Bool) : Option String :=
  if !p.closed then none
  else if let some a := s.writes.find? (fun a => (p.ports.lookup a).any inPorts.contains) then
    some s!"{a} stands on {(p.ports.lookup a).getD ""}, and what comes in at a port is written by the port alone"
  else if p.nested && !s.lends.isEmpty then some s!"{p.name} is nested. use a scalar or child pair in its cursor for temporary work"
  else if !named then some s!"{p.name} is closed: a law of it names what it is given, as  law name(a, b) of {p.name}"
  else match s.asked.head? with
    | some f => some s!"{p.name} is closed, and {f} is a look. write what it finds as a law, do it and undo it"
    | none => ((p.asks s).head?.map fun f => s!"{p.name} is closed, and {f} is not written in glean. say it under fns").orElse fun _ => s.loose p.lent []

/-! ### how it is written -/

declare_syntax_cat gex
declare_syntax_cat gst (behavior := both)
declare_syntax_cat gty
syntax num : gex
syntax ident : gex
syntax ident noWs "[" gex,* "]" : gex
syntax ident noWs "(" gex,* ")" : gex
syntax "(" gex ")" : gex
syntax:75 "-" gex:75 : gex
syntax:75 "!" gex:75 : gex
syntax:75 "~" gex:75 : gex
syntax:70 gex:70 " * " gex:71 : gex
syntax:70 gex:70 " / " gex:71 : gex
syntax:70 gex:70 " % " gex:71 : gex
syntax:65 gex:65 " + " gex:66 : gex
syntax:65 gex:65 " - " gex:66 : gex
syntax:60 gex:60 " << " gex:61 : gex
syntax:60 gex:60 " >> " gex:61 : gex
syntax:50 gex:51 " < " gex:51 : gex
syntax:50 gex:51 " <= " gex:51 : gex
syntax:50 gex:51 " > " gex:51 : gex
syntax:50 gex:51 " >= " gex:51 : gex
syntax:50 gex:51 " == " gex:51 : gex
syntax:50 gex:51 " != " gex:51 : gex
syntax:46 gex:46 " & " gex:47 : gex
syntax:44 gex:44 " ^ " gex:45 : gex
syntax:42 gex:42 " | " gex:43 : gex
syntax:35 gex:36 " && " gex:35 : gex
syntax:30 gex:31 " || " gex:30 : gex
syntax:20 gex:21 " ? " gex:20 " : " gex:20 : gex

syntax "{" gst* "}" : gst
syntax ident noWs "[" gex,* "]" " += " gex : gst
syntax ident noWs "[" gex,* "]" " -= " gex : gst
syntax ident noWs "[" gex,* "]" " ^= " gex : gst
syntax &"turn " ident noWs "[" gex,* "]" : gst
syntax ident noWs "[" gex,* "]" " <-> " ident noWs "[" gex,* "]" : gst
syntax &"trade " ident noWs "[" gex,* "]" &" by " gex ", " ident noWs "[" gex,* "]" &" by " gex : gst
syntax &"when " gex gst : gst
syntax "let " ident " = " gex : gst
syntax &"each " ident " < " gex:51 gst : gst
syntax &"once " ident noWs "[" gex,* "]" &" when " gex gst : gst
syntax "with " ident noWs "(" gex,* ")" gst : gst
syntax "do " ident (" where " (ident " = " ident),+)? : gst
syntax &"rungs " ident &" of " gex gst : gst
syntax &"undo " ident (" where " (ident " = " ident),+)? : gst
syntax &"borrow " ident noWs "[" num "]" gst : gst
syntax &"question " ident (&" on " ident noWs "[" num "]")? gst : gst
syntax "question!" ident ident (&" on " ident noWs "[" num "]")? gst : term
syntax "ex!" gex : term
syntax "st!" ident gst : term
open Lean in
macro_rules
  | `(ex! $n:num) => `(Ex.num $n)
  | `(ex! $x:ident) => `(Ex.var $(quote (toString x.getId)))
  | `(ex! $a:ident[$i,*]) => `(Ex.at $(quote (toString a.getId)) [$[ex! $i],*])
  | `(ex! $a:ident($i,*)) => `(Ex.seen $(quote (toString a.getId)) [$[ex! $i],*])
  | `(ex! ($a)) => `(ex! $a)
  | `(ex! -$a) => `(Ex.seen "-" [ex! $a]) | `(ex! !$a) => `(Ex.seen "!" [ex! $a]) | `(ex! ~$a) => `(Ex.seen "~" [ex! $a])
  | `(ex! $a * $b) => `(Ex.seen "*" [ex! $a, ex! $b]) | `(ex! $a / $b) => `(Ex.seen "/" [ex! $a, ex! $b]) | `(ex! $a % $b) => `(Ex.seen "%" [ex! $a, ex! $b])
  | `(ex! $a + $b) => `(Ex.seen "+" [ex! $a, ex! $b]) | `(ex! $a - $b) => `(Ex.seen "-" [ex! $a, ex! $b])
  | `(ex! $a << $b) => `(Ex.seen "<<" [ex! $a, ex! $b]) | `(ex! $a >> $b) => `(Ex.seen ">>" [ex! $a, ex! $b])
  | `(ex! $a < $b) => `(Ex.seen "<" [ex! $a, ex! $b]) | `(ex! $a <= $b) => `(Ex.seen "<=" [ex! $a, ex! $b])
  | `(ex! $a > $b) => `(Ex.seen ">" [ex! $a, ex! $b]) | `(ex! $a >= $b) => `(Ex.seen ">=" [ex! $a, ex! $b])
  | `(ex! $a == $b) => `(Ex.seen "==" [ex! $a, ex! $b]) | `(ex! $a != $b) => `(Ex.seen "!=" [ex! $a, ex! $b])
  | `(ex! $a & $b) => `(Ex.seen "&" [ex! $a, ex! $b]) | `(ex! $a ^ $b) => `(Ex.seen "^" [ex! $a, ex! $b]) | `(ex! $a | $b) => `(Ex.seen "|" [ex! $a, ex! $b])
  | `(ex! $a && $b) => `(Ex.seen "&&" [ex! $a, ex! $b]) | `(ex! $a || $b) => `(Ex.seen "||" [ex! $a, ex! $b])
  | `(ex! $c ? $a : $b) => `(Ex.seen "?" [ex! $c, ex! $a, ex! $b])
open Lean in
macro_rules
  | `(st! $p { $s* }) => do
      let mut o ← `(St.skip)
      for q in s.reverse do
        match q with
        | `(gst| let $x = $e) => o ← `(St.let $(quote (toString x.getId)) (ex! $e) $o)
        | _ => o ← `(St.seq (st! $p $q) $o)
      pure o
  | `(st! $_p $a:ident[$i,*] += $e) => `(St.act .add $(quote (toString a.getId)) [$[ex! $i],*] (ex! $e))
  | `(st! $_p $a:ident[$i,*] -= $e) => `(St.act .sub $(quote (toString a.getId)) [$[ex! $i],*] (ex! $e))
  | `(st! $_p $a:ident[$i,*] ^= $e) => `(St.act .flip $(quote (toString a.getId)) [$[ex! $i],*] (ex! $e))
  | `(st! $_p turn $a:ident[$i,*]) => `(St.act .turn $(quote (toString a.getId)) [$[ex! $i],*] (.num 0))
  | `(st! $_p $a:ident[$i,*] <-> $b:ident[$j,*]) => `(St.swap $(quote (toString a.getId)) [$[ex! $i],*] $(quote (toString b.getId)) [$[ex! $j],*])
  | `(st! $_p trade $a:ident[$i,*] by $m, $b:ident[$j,*] by $n) => `(St.trade $(quote (toString a.getId)) [$[ex! $i],*] (ex! $m) $(quote (toString b.getId)) [$[ex! $j],*] (ex! $n))
  | `(st! $p when $c $s) => `(St.when (ex! $c) (st! $p $s))
  | `(st! $p each $x < $n $s) => `(St.each true $(quote (toString x.getId)) (ex! $n) (st! $p $s))
  | `(st! $p once $a:ident[$i,*] when $c $s) => `(St.once true $(quote (toString a.getId)) [$[ex! $i],*] (ex! $c) (st! $p $s))
  | `(st! $p with $f($i,*) $s) => `(St.with $p $(quote (toString f.getId)) [$[ex! $i],*] (st! $p $s))
  | `(st! $p rungs $j:ident of $n $s) => `(St.each true $(quote (toString j.getId)) (Ex.num 63) (St.when (Ex.seen "&" [Ex.seen ">>" [(ex! $n), Ex.var $(quote (toString j.getId))], Ex.num 1]) (st! $p $s)))
  | `(st! $_p do $q) => `($q)
  | `(st! $_p do $q where $[$a = $b],*) => do
      let l : Array (TSyntax `term) ← (a.zip b).mapM fun (x, y) => `(($(quote (toString x.getId)), $(quote (toString y.getId))))
      `(St.named (fun x => (List.lookup x [$l,*]).getD x) $q)
  | `(st! $p undo $q $[where $[$a = $b],*]?) => match a, b with
    | some a, some b => `(St.back (st! $p do $q where $[$a = $b],*))
    | _, _ => `(St.back $q)
  | `(st! $p borrow $a[$n] $s) => `(St.lend $(quote (toString a.getId)) $n (st! $p $s))
  | `(st! $p question $q $[on $a[$n]]? $s) => `(Question.step (question! $p $q $[on $a[$n]]? $s))
  | `(question! $p $q on $a[$n] $s) =>
      `(Question.mk $q (st! $p $s) (some ($(quote (toString a.getId)), $n)))
  | `(question! $p $q $s) => `(Question.mk $q (st! $p $s) none)

/-! ### what was refused

a world, a law, a part or a journey that is refused is said so once, where it is declared. what is declared afterwards and needs
it is not checked, and nothing more is said of it. -/

open Lean Elab Command in
def gone (x : Name) : CommandElabM Bool := return (← getOptions).getBool (`glean.gone ++ x)
open Lean Elab Command in
def goes (x : Name) : CommandElabM Unit := modifyScope fun s => { s with opts := (s.opts.setBool (`glean.gone ++ x) true).setBool `glean.refused true }
open Lean Elab Command in
/-- a declaration under its name. where it is refused its name is kept as gone -/
def held (x : Name) (does : CommandElabM Unit) : CommandElabM Unit := do
  try does catch e => goes x; throw e
  if (← get).messages.hasErrors then goes x
open Lean Elab Command in
/-- whether a name is written here as a world, or as a step -/
def isA (kind x : Name) : CommandElabM Bool := return match (← getEnv).find? x with | some c => c.type.isConstOf kind | none => false
/-- the parts a step does and undoes -/
partial def partsDone (stx : Lean.Syntax) : Array Lean.Ident :=
  let here : Array Lean.Ident := match (⟨stx⟩ : Lean.TSyntax `gst) with
    | `(gst| question $q:ident $[on $_[$_]]? $_) => #[q]
    | `(gst| do $q:ident $[where $[$_ = $_],*]?) => #[q]
    | `(gst| undo $q:ident $[where $[$_ = $_],*]?) => #[q]
    | _ => #[]
  stx.getArgs.foldl (fun l a => l ++ partsDone a) here
open Lean Elab Command in
/-- the questions written here and those a part brings with it, under the names the law actually uses. the inverse
has the same registers to keep apart. only the step goes to the machine -/
partial def questionsIn (p : Ident) (stx : Syntax) : CommandElabM (Array (TSyntax `term)) := do
  let mut found := #[]
  match (⟨stx⟩ : TSyntax `gst) with
  | `(gst| question $q:ident $[on $a[$n]]? $s) =>
    found := found.push (← `([question! $p $q $[on $a[$n]]? $s]))
    let qs := mkIdentFrom q (q.getId ++ `questions)
    if (← getEnv).contains qs.getId then found := found.push (← `($qs))
  | `(gst| do $q:ident $[where $[$a = $b],*]?)
  | `(gst| undo $q:ident $[where $[$a = $b],*]?) =>
    let qs := mkIdentFrom q (q.getId ++ `questions)
    if (← getEnv).contains qs.getId then
      match a, b with
      | some a, some b =>
        let l : Array (TSyntax `term) ← (a.zip b).mapM fun (x, y) => `(($(quote (toString x.getId)), $(quote (toString y.getId))))
        found := found.push (← `(List.map (Question.named (fun x => (List.lookup x [$l,*]).getD x)) $qs))
      | _, _ => found := found.push (← `($qs))
  | _ => pure ()
  for s in stx.getArgs do found := found ++ (← questionsIn p s)
  return found

open Lean Elab Command in
def stepCmd (n p : Ident) (s : TSyntax `gst) : CommandElabM Bool := do
  elabCommand (← `(def $n : St := st! $p $s))
  let qs ← questionsIn p s.raw
  if qs.isEmpty then return false
  elabCommand (← `(def $(mkIdentFrom n (n.getId ++ `questions)) : List Question := List.flatten [$qs,*]))
  return true

/-- whether a step asks a look -/
partial def asksLook (stx : Lean.Syntax) : Bool :=
  (match (⟨stx⟩ : Lean.TSyntax `gst) with | `(gst| with $_:ident($_,*) $_:gst) => true | _ => false) || stx.getArgs.any asksLook

/-- The driver resolves a library name against the fixed modules in this compiler.
Each module has a declaration of its own. A use in a comment imports nothing. -/
syntax "use " ident : command
open Lean Elab Command in
elab_rules : command
  | `(use $n:ident) => do
    unless (← getEnv).contains (`glean.builtin ++ n.getId) do
      throwErrorAt n "use a built-in library at the start of a line. see glean --library"

syntax gsize := ident (" < " gex:51)?
syntax gclock := &" struck" &" at " gex &" from " "-"? num
syntax greg := atomic(ident noWs "[") gsize,* "]" " : " gty (&" is " str)? (&" lent")? (&" on " ident)? (gclock)?
syntax gtable := atomic(ident noWs "(") ident,* ")" &" is " str (&" all " str)?
syntax glook := atomic(ident noWs "(") ident,* ")" &" is " str (&" of " ident,+)? &" makes " ident,+
syntax gfn := atomic(ident noWs "(") ident,* ")" " = " gex
syntax ident : gty
syntax "-"? num "..<" num (&" as " ident)? : gty
syntax (docComment)? "world " ident (&" closed")? (&" nested")? " where" &" registers" (ppLine colGt greg)* (&" fns" (ppLine colGt gfn)*)? (&" tables" (ppLine colGt gtable)*)? (&" looks" (ppLine colGt glook)*)? : command
syntax (docComment)? "law " ident " of " ident str gst : command
syntax (docComment)? "law " ident noWs "(" ident,* ")" " of " ident gst : command

/-- the name a program keeps what stands on a port under. it can not be written in a program, so no world, law or journey takes it -/
def portKey (port : String) : Lean.Name := .str (.str .anonymous "the ports of glean") port
/-- and the name it keeps how a register of the nest is kept under -/
def nestKey (register : String) : Lean.Name := .str (.str .anonymous "the nest of glean") register
instance : Lean.Quote Int where
  quote | .ofNat n => Lean.Syntax.mkCApp ``Int.ofNat #[Lean.quote n] | .negSucc n => Lean.Syntax.mkCApp ``Int.negSucc #[Lean.quote n]
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? world $w:ident $[closed%$cl]? $[nested%$nw]? where registers $[$rs:greg]* $[fns $[$fs:gfn]*]? $[tables $[$ts:gtable]*]? $[looks $[$ls:glook]*]?) => held w.getId do
    let str (x : Ident) : TSyntax `term := quote (toString x.getId)
    if nw.isSome && cl.isSome then throwErrorAt w "nested already closes the world. write world name nested where"
    let mut regs : Array (TSyntax `term) := #[]
    let mut counts : Array (TSyntax `term) := #[]
    let mut ports : Array (TSyntax `term) := #[]
    let mut stands : Array (String × String) := #[]
    let mut reaches : Array (String × String) := #[]
    for r in rs do
      let `(greg| $a:ident[$is:gsize,*] : $ty:gty $[is $pl:str]? $[lent%$ln]? $[on $po:ident]? $[$ck:gclock]?) := r | throwErrorAt r "a register is written  name[places] : numbers"
      if let some po := po then
        let port := toString po.getId
        if nw.isSome then throwErrorAt w s!"{a.getId} is on {port}. a port is of a closed world, where every byte is laid, and a nested world is a cursor"
        if pl.isSome || ln.isSome then throwErrorAt w s!"{a.getId} is on {port}: it is laid here, as  name[places] : numbers on {port}"
        if let some (.defnInfo d) := (← getEnv).find? (portKey port) then
          let was := match d.value with | .lit (.strVal s) => s | _ => "another register"
          throwErrorAt w s!"{a.getId} is on {port}, and {was} stands on it already. one register stands on a port"
        ports := ports.push (← `(($(str a), $(quote port))))
        stands := stands.push (toString a.getId, port)
      if nw.isSome then
        if pl.isSome || ln.isSome then
          throwErrorAt w s!"{a.getId} belongs to the nested cursor. declare it here as a scalar or child pair"
        unless is.getElems.size == 1 do
          throwErrorAt w s!"{a.getId} needs one index in a nested cursor"
        unless (← match ty with
          | `(gty| $_t:ident) => pure true
          | _ => pure false) do
          throwErrorAt w s!"{a.getId} needs a fixed machine type in a nested cursor"
      let mut names : Array (TSyntax `term) := #[]; let mut sizes : Array (TSyntax `term) := #[]; let mut many : Array (TSyntax `term) := #[]; let mut plain := ""; let mut ofNest := false; let mut one := ""
      for i in is.getElems do
        let `(gsize| $x:ident $[< $n:gex]?) := i | throwErrorAt i "a place is a name, or a name and how many there are"
        if nw.isSome then
          let why := s!"{a.getId} needs the literal extent 1 or 2 in a nested cursor"
          match n with
          | none => ofNest := true
          | some extent =>
            let `(gex| $size:num) := extent | throwErrorAt w why
            unless size.getNat == 1 || size.getNat == 2 do throwErrorAt w why
        else if cl.isSome && n.isNone && pl.isNone && ln.isNone && is.getElems.size == 1 then
          ofNest := true                                     -- a closed world reaches the nest as a cursor does
        names := names.push (str x); plain := plain ++ s!"[${x.getId}]"; one := s!"${x.getId}"
        if let some n := n then
          sizes := sizes.push (← `(Ex.c ⟨"", [], [], [], [], false, false, [], []⟩ [] (ex! $n)))
          many := many.push (← `(Ex.count (ex! $n)))
      if ofNest then
        let kept ← match ty with
          | `(gty| $t:ident) => pure (toString t.getId)
          | _ => throwErrorAt w s!"{a.getId} is of the nest and needs a fixed machine type"
        if let some (.defnInfo d) := (← getEnv).find? (nestKey (toString a.getId)) then
          if let .lit (.strVal was) := d.value then
            unless was.startsWith (kept ++ " ") do
              throwErrorAt w s!"{a.getId} is of the nest, and it is kept as {was}. a register of the nest is one register in every world that reaches it"
        else reaches := reaches.push (toString a.getId, kept)
      let (ring, type) ← match ty with
        | `(gty| $t:ident) => match machine (toString t.getId) with
          | some (g, c) => pure (← `(Ring.mk $(quote g.lo) $(quote g.m)), c)
          | none => throwErrorAt t "the numbers are i8 i16 i32 i64 u8 u16 u32 u64, or lo ..< hi"
        | `(gty| $[-%$neg]? $a:num ..< $b:num $[as $t]?) =>
          let lo : Int := if neg.isSome then - a.getNat else a.getNat
          let m : Int := b.getNat - lo
          let c := (t.bind fun t => (machine (toString t.getId)).map (·.2)).getD (if m ≤ 2 ^ 30 then "int32_t" else "int64_t")
          pure (← `(Ring.mk $(quote lo) $(quote m)), c)
        | _ => throwErrorAt ty "the numbers are i8 i16 i32 i64 u8 u16 u32 u64, or lo ..< hi"
      let clock ← match ck with
        | some c => match c with
          | `(gclock| struck at $e:gex from $[-%$neg]? $z:num) => let z : Int := if neg.isSome then - z.getNat else z.getNat; `(some ($(quote z), ex! $e))
          | _ => throwErrorAt c "a stamp is written  struck at CLOCK from NUMBER"
        | none => `(none)
      if ln.isSome && (pl.isSome || sizes.size > 0 || names.size != 1) then throwErrorAt w s!"{a.getId} is lent: it is written  name[k] : numbers lent  and is laid where it is borrowed"
      let place : TSyntax `term := match pl with
        | some p => ⟨p.raw⟩
        | none => if ofNest then quote s!"(*glean_nest_put(w, UINT64_C({nestName (toString a.getId)}), (uint64_t)({one})))" else quote ((if ln.isSome then s!"{a.getId}" else s!"w->{a.getId}") ++ plain)
      let own : TSyntax `term ← if pl.isSome || ln.isSome then `([]) else `([$sizes,*])
      regs := regs.push (← `((Reg.mk $(str a) $ring [$names,*] $clock $(quote type) $place, $own)))
      counts := counts.push (← if pl.isSome || ln.isSome then `([]) else `([$many,*]))
    let mut tabs : Array (TSyntax `term) := #[]
    for t in ts.getD #[] do
      let `(gtable| $a:ident($is:ident,*) is $pl:str $[all $all:str]?) := t | throwErrorAt t "a table is written  name(places) is \"place in c\""
      tabs := tabs.push (← `(Table.mk $(str a) [$(is.getElems.map str),*] $pl $(match all with | some x => (⟨x.raw⟩ : TSyntax `term) | none => quote "")))
    let mut looks : Array (TSyntax `term) := #[]
    for l in ls.getD #[] do
      let `(glook| $a:ident($is:ident,*) is $call:str $[of $rd:ident,*]? makes $mk:ident,*) := l | throwErrorAt l "a look is written  name(arguments) is \"call in c\" of registers makes tables"
      looks := looks.push (← `(Look.mk $(str a) [$(is.getElems.map str),*] $call [$((rd.map (·.getElems)).getD #[] |>.map str),*] [$(mk.getElems.map str),*]))
    let mut fns : Array (TSyntax `term) := #[]
    for f in fs.getD #[] do
      let `(gfn| $a:ident($is:ident,*) = $e:gex) := f | throwErrorAt f "a fn is written  name(what it is given) = what it is worth"
      fns := fns.push (← `(Fn.mk $(str a) [$(is.getElems.map str),*] (ex! $e)))
    elabCommand (← `(def $w : Place := ⟨$(str w), [$regs,*], [$tabs,*], [$looks,*], [$fns,*], $(quote (cl.isSome || nw.isSome)), $(quote nw.isSome), [$counts,*], [$ports,*]⟩))
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(Place.wrong $w)) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt w m
    for (a, port) in stands do                             -- what stands on a port is known to the whole program
      elabCommand (← `(def $(mkIdent (portKey port)) : String := $(quote s!"{a} of {w.getId}")))
    for (a, kept) in reaches do                            -- and so is how a register of the nest is kept
      elabCommand (← `(def $(mkIdent (nestKey a)) : String := $(quote s!"{kept} in {w.getId}")))
    if nw.isSome then
      elabCommand (← `(theorem $(mkIdentFrom w (w.getId ++ `cursor_fits)) :
        cursorFits (Place.regs $w) = true := by decide +kernel))

/-- what `law` writes under a name: the step, and its c -/
structure Law where
  name : String
  place : Place
  args : String
  step : St
  named : Bool                                         -- what it is given is named in glean
  params : List String := []                           -- and those names, in their order
  questions : List Question := []
def Law.print (l : Law) : String := l.step.print l.place l.name l.args
def jstr (s : String) : String := "\"" ++ ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n" ++ "\""
def jlist (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"
/-- what a world is, for whoever has to know that all of it was written here: its registers and how they are laid, its laws, and
everything it takes from c that glean did not print. in a closed world that last list is empty, and it could not be otherwise -/
def Place.seal (p : Place) (above : String) (laws : List Law) : String :=
  let size (k : String) : String := if k.isNat then k else jstr k
  let regs := p.regs.map fun (r, n) => s!"\{\"name\": {jstr r.name}, \"type\": {jstr (typeSaid r.type)}, \"from\": {r.ring.lo}, \"numbers\": {r.ring.m}, \"laid\": {jlist (n.map size)}{match p.ports.lookup r.name with | some port => s!", \"on\": {jstr port}" | none => ""}}"
  let foreign := (if above == "" then [] else [above]) ++ (p.regs.filter fun (r, n) => n = [] && !p.lent.contains r.name && !p.nests.contains r.name).map (·.1.place) ++ p.tables.map (·.place) ++ p.looks.map (·.call)
    ++ laws.filterMap (fun l => if l.named then none else some l.args) ++ ((laws.map fun l => p.asks l.step).flatten).eraseDups
  let describe (q : Question) := s!"\{\"kept\": {jlist ((q.kept p.decl).eraseDups.map jstr)}, \"answer\": {jlist (q.answer.writes.eraseDups.map jstr)}}"
  let questions (l : Law) := if l.questions.isEmpty then "" else s!", \"questions\": {jlist (l.questions.map describe)}"
  let said := laws.map fun l => s!"\{\"name\": {jstr l.name}, \"named\": {l.named}, \"given\": {jlist (l.params.map jstr)}, \"rungs\": {l.step.rungs}, \"borrows\": {l.step.lends.length}, \"strung\": {(l.step.lends.filter fun (a, s) => s.strung p.decl a && s.back.strung p.decl a).length}, \"asks\": {jlist ((p.asks l.step).map jstr)}{questions l}}"
  let layout := if p.nested then s!" \"nested\": true, \"cursor_bytes\": {cursorBytes p.regs}, \"nest\": {jlist (p.nests.map jstr)},"
    else if !p.nests.isEmpty then s!" \"nest\": {jlist (p.nests.map jstr)}," else ""
  let own := p.regs.filter (·.2 ≠ [])
  let wide (r : Reg) : Nat := (String.ofList (r.type.toList.filter Char.isDigit)).toNat! / 8
  let bytes := if own.all (fun (_, n) => n.all String.isNat) then toString ((own.map fun (r, n) => wide r * (n.map String.toNat!).foldl (· * ·) 1).foldl (· + ·) 0) else jstr p.bytes
  s!"\{\"glean\": \"0.14.0\", \"world\": {jstr p.name}, \"closed\": {p.closed},{layout} \"bytes\": {bytes},\n \"registers\": {jlist regs},\n \"lent\": {jlist (p.lent.map jstr)},\n \"fns\": {jlist (p.fns.map (jstr ·.name))},\n \"laws\": {jlist said},\n \"foreign\": {jlist (foreign.map jstr)}}"
/-- a whole file of c: what stands above it, the memory, and the laws. asked for its seal, it says what it is instead -/
def speak (above : String) (p : Place) (laws : List Law) : IO Unit := do
  if p.nested then
    if let some m := p.wrong then throw (IO.userError m)
    unless above.isEmpty do throw (IO.userError s!"{p.name} is nested. keep the C preamble empty")
    for l in laws do
      unless l.place.nested && l.place.name == p.name do
        throw (IO.userError s!"{l.name} must belong to the nested world {p.name}")
      if let some m := p.shut l.step l.named then throw (IO.userError m)
  if (← IO.getEnv "GLEAN_SEAL").isSome then IO.println (p.seal above laws)
  else
    let bound := if p.nested then s!"_Static_assert(sizeof({p.name}) <= 4096, \"nested cursor exceeds 4096 bytes\");\n" else ""
    let nest := if p.nests.isEmpty then "" else "/* a register of the nest has a place at every address. it is known by its name, the cursor reaches it through these two, and whoever holds the nest says them */\n#include <stdint.h>\nuint64_t glean_nest_get(const void *cursor, uint64_t name, uint64_t at);\nuint64_t *glean_nest_put(void *cursor, uint64_t name, uint64_t at);\n"
    IO.print (nest ++ head ++ above ++ p.print ++ bound ++ String.join (laws.map Law.print))

open Lean Elab Command Term Meta in
/-- a law under its name: the step, why it is refused if it is, and otherwise its theorems and its c -/
def lawCmd (n w : Ident) (args : TSyntax `term) (named : Bool) (params : Array String) (s : TSyntax `gst) : CommandElabM Unit := do
  let said := mkIdentFrom n (n.getId ++ `c)
  let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
  let asked ← stepCmd n w s
  let qs := mkIdentFrom n (n.getId ++ `questions)
  if asked then
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(List.findSome? (Question.wrong $w) $qs)) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt s "this question needs another form\n  {m}"
    elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `questions_separate)) :
      List.all $qs (fun q => Question.separate q (Place.decl $w)) = true := by decide +kernel))
  let why ← liftTermElabM do
    let e ← Term.elabTerm (← `(St.loses $w $n)) (some ty)
    unsafe evalExpr (Option String) ty (← instantiateMVars e)
  if let some m := why then throwErrorAt s "this law would lose something\n  {m}"
  let out ← liftTermElabM do
    let e ← Term.elabTerm (← `(Place.shut $w $n $(quote named))) (some ty)
    unsafe evalExpr (Option String) ty (← instantiateMVars e)
  if let some m := out then throwErrorAt s "this law is not of its world\n  {m}"
  elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `loses_nothing)) : St.ok (Place.decl $w) $n = true := by decide +kernel))
  elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `returns)) (L : Looks) (r : Names) (t : Tables) (v : World) (f : (Place.decl $w).fits v) (h : St.sound (Place.decl $w) L r t $n v) :
    St.run (Place.decl $w) L r t (St.back $n) (St.run (Place.decl $w) L r t $n v) = v := returns _ L $n $(mkIdentFrom n (n.getId ++ `loses_nothing)) r t v f h))
  let questions ← if asked then `($qs) else `([])
  elabCommand (← `(def $said : Law := ⟨$(quote (toString n.getId)), $w, $args, $n, $(quote named), $(quote params.toList), $questions⟩))
open Lean Elab Command in
/-- whether a law or a part may be checked: its world and the parts it does are written here. one of them that was refused takes it
along without a word, and one that was never written is said -/
def stands (n : Ident) (w : Option Ident) (s : TSyntax `gst) : CommandElabM Bool := do
  if let some w := w then
    if (← gone w.getId) then goes n.getId; return false
    unless (← isA ``Place w.getId) do goes n.getId; throwErrorAt w "{w.getId} is not a world that is written here"
  for q in partsDone s.raw do
    if (← gone q.getId) then goes n.getId; return false
    unless (← isA ``St q.getId) do goes n.getId; throwErrorAt q "{q.getId} is not a part that is written here"
  return true
/-- a part: a step under a name, done and undone inside laws. it is of no world unless it asks a look, and it is checked in every
law that does it, in the world of that law -/
syntax (docComment)? "part " ident (" of " ident)? gst : command
open Lean Elab Command in
elab_rules : command
  | `($[$_:docComment]? part $n:ident $[of $w:ident]? $s:gst) => do
    if w.isNone && asksLook s.raw then
      goes n.getId; throwErrorAt n "{n.getId} asks a look, and a look is of a world. a part that asks one names its world, as  part {n.getId} of world"
    if (← stands n w s) then held n.getId (do discard <| stepCmd n (w.getD (mkIdent `«no world»)) s)
open Lean Elab Command in
elab_rules : command
  | `($[$_:docComment]? law $n:ident of $w:ident $args:str $s:gst) => do
    if (← stands n w s) then held n.getId (lawCmd n w ⟨args.raw⟩ false #[] s)
  | `($[$_:docComment]? law $n:ident($ps:ident,*) of $w:ident $s:gst) => do
    if (← stands n w s) then held n.getId <| lawCmd n w (quote (s!"{w.getId} *w" ++ String.join (ps.getElems.toList.map fun p => s!", int64_t {cname (toString p.getId)}"))) true (ps.getElems.map fun p => toString p.getId) s

/-! ### a journey

laws done one after another, out and then back. a journey is written forward, like a law, and no way back is written for it: the
machine that goes on it reads it from its end, and every law it did is undone, last first. a journey is given numbers and nothing
else, so whatever it moves is moved by a law. -/

/-- what a journey does: a law, out or back, with the numbers it is given; the same things a number of times, counted; or a round,
which has to leave everything where it found it -/
inductive Jo where
  | go (name : String) (back : Bool) (nums : List Ex)
  | each (x : String) (n : Ex) (body : List Jo)
  | round (body : List Jo)
  | cross (port : String)
deriving Repr, Inhabited
structure Journey where
  name : String
  steps : List Jo
deriving Repr, Inhabited

mutual
/-- a number of a journey is worked out from numbers and counters alone -/
def Ex.counted (xs : List String) : Ex → Option String
  | .num _ => none
  | .var x => if xs.contains x then none else some s!"{x} is not a counter of this journey"
  | .at a _ => some s!"a journey is given numbers, and {a} is a register. what a register says is read by a law"
  | .seen f i => if ops.contains f || ["-", "!", "~", "?"].contains f then counteds xs i else some s!"a journey is given numbers, and {f} is worked out by a law"
def counteds (xs : List String) : List Ex → Option String | [] => none | e :: l => (e.counted xs).orElse fun _ => counteds xs l
end
mutual
/-- why a journey can not be gone on -/
def Jo.wrong (laws : List Law) (xs : List String) : Jo → Option String
  | .go n _ nums => match laws.find? (·.name == n) with
    | none => some s!"{n} is not a law that is written here"
    | some l =>
      if !l.named then some s!"{n} is given in c. a journey does a law that names what it is given, as  law {n}(a, b) of {l.place.name}"
      else if !l.place.closed then some s!"{n} is a law of {l.place.name}, which is open. a journey is of closed worlds: write  world {l.place.name} closed where"
      else if nums.length != l.params.length then some s!"{n} is given {nums.length} numbers and takes {l.params.length}"
      else if nums.length > 7 then some s!"{n} takes {nums.length} numbers, and an instruction carries seven"
      else counteds xs nums
  | .each x n body => (n.counted xs).orElse fun _ => if x != "" && xs.contains x then some s!"{x} is counted twice" else wrongs laws (if x == "" then xs else x :: xs) body
  | .round body => wrongs laws xs body
  | .cross p => if portNames.contains p then none else some s!"{p} stands alone, and the machine has no port of that name. a law is done as  {p}(numbers)  and the ports are light, sound and touch"
def wrongs (laws : List Law) (xs : List String) : List Jo → Option String | [] => none | j :: l => (j.wrong laws xs).orElse fun _ => wrongs laws xs l
end

declare_syntax_cat gjo (behavior := both)
syntax ident noWs "(" gex,* ")" : gjo
syntax &"back " ident noWs "(" gex,* ")" : gjo
syntax &"each " ident " < " gex:51 "{" gjo* "}" : gjo
syntax gex:51 &" times " "{" gjo* "}" : gjo
syntax &"round " "{" gjo* "}" : gjo
syntax ident : gjo
syntax "jo!" gjo : term
open Lean in
macro_rules
  | `(jo! $n:ident($a,*)) => `(Jo.go $(quote (toString n.getId)) false [$[ex! $a],*])
  | `(jo! back $n:ident($a,*)) => `(Jo.go $(quote (toString n.getId)) true [$[ex! $a],*])
  | `(jo! each $x:ident < $n { $s* }) => `(Jo.each $(quote (toString x.getId)) (ex! $n) [$[jo! $s],*])
  | `(jo! $n:gex times { $s* }) => `(Jo.each "" (ex! $n) [$[jo! $s],*])
  | `(jo! round { $s* }) => `(Jo.round [$[jo! $s],*])
  | `(jo! $p:ident) => `(Jo.cross $(quote (toString p.getId)))
open Lean in
/-- the laws a journey names, where they stand in it -/
partial def joLaws : TSyntax `gjo → Array Ident
  | `(gjo| $n:ident($_,*)) => #[n]
  | `(gjo| back $n:ident($_,*)) => #[n]
  | `(gjo| each $_:ident < $_ { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | `(gjo| $_:gex times { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | `(gjo| round { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | _ => #[]
open Lean in
/-- the ports a journey crosses, where they stand in it -/
partial def joPorts : TSyntax `gjo → Array Ident
  | `(gjo| each $_:ident < $_ { $s* }) => s.foldl (fun l q => l ++ joPorts q) #[]
  | `(gjo| $_:gex times { $s* }) => s.foldl (fun l q => l ++ joPorts q) #[]
  | `(gjo| round { $s* }) => s.foldl (fun l q => l ++ joPorts q) #[]
  | `(gjo| $p:ident) => #[p]
  | _ => #[]
/-- a journey under its name. every law it does has to be written here, closed, and given as many numbers as it takes -/
syntax (docComment)? "journey " ident "{" gjo* "}" : command
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? journey $n:ident { $s:gjo* }) => do
    for q in s do
      for x in joLaws q do
        if (← gone x.getId) then goes n.getId; return      -- a law of it was refused, and that was said where the law stands
    held n.getId do
    let mut laws : Array Ident := #[]
    for q in s do
      for x in joLaws q do
        unless (← getEnv).contains (x.getId ++ `c) do throwErrorAt x "{x.getId} is not a law that is written here"
        unless laws.any (·.getId == x.getId) do laws := laws.push x
    let cs : Array (TSyntax `term) := laws.map fun x => ⟨(mkIdentFrom x (x.getId ++ `c)).raw⟩
    elabCommand (← `(def $n : Journey := ⟨$(quote (toString n.getId)), [$[jo! $s],*]⟩))
    -- Keep exactly the checked declarations used in this journey, including imported laws.
    elabCommand (← `(def $(mkIdentFrom n (n.getId ++ `usedLaws)) : List Law := [$cs,*]))
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(wrongs [$cs,*] [] (Journey.steps $n))) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt n m
    for q in s do
      for x in joPorts q do
        unless (← getEnv).contains (portKey (toString x.getId)) do
          throwErrorAt n s!"nothing here is on {x.getId}. a register stands on a port as  name[places] : numbers on {x.getId}"

/-- every name a line writes -/
partial def namesIn (stx : Lean.Syntax) : Array Lean.Name := match stx with | .ident _ _ x _ => #[x] | _ => stx.getArgs.foldl (fun l a => l ++ namesIn a) #[]
/-- the last line of a program, which names its worlds, its laws and its journeys to be said, sealed or gone on. a program that was
refused has none: what is wrong with it was said where it stands -/
syntax "glean_last% " command : command
open Lean Elab Command in
elab_rules : command
  | `(glean_last% $c:command) => do
    if (← getOptions).getBool `glean.refused then return
    for x in namesIn c.raw do
      unless x == `main || x == `IO || x == `Unit || (`glean).isPrefixOf x || (← getEnv).contains x do return
    elabCommand c

/-! ### what the machine is handed

a program as it was checked: its worlds with every register and how it is laid, its laws with the way back the kernel made of each,
and its journeys. the machine reads this and nothing else, so it does a law's way back without making one. -/

def version : String := "0.14.0"
mutual
def Ex.j : Ex → String
  | .num n => s!"[\"n\", \"{n}\"]" | .var x => s!"[\"v\", {jstr x}]"
  | .at a i => s!"[\"a\", {jstr a}, {jlist (js i)}]" | .seen f i => s!"[\"s\", {jstr f}, {jlist (js i)}]"
def js : List Ex → List String | [] => [] | e :: l => e.j :: js l
end
/-- the steps of a step, one after another -/
def St.parts : St → List St | .seq s t => s.parts ++ t.parts | .skip => [] | s => [s]
partial def St.j (D : Decl) : St → String
  | .skip => "[\"skip\"]"
  | .act o a i e => s!"[\"act\", \"{match o with | .add => "add" | .sub => "sub" | .flip => "flip" | .turn => "turn"}\", {jstr a}, {jlist (js i)}, {e.j}]"
  | .swap a i b j => s!"[\"swap\", {jstr a}, {jlist (js i)}, {jstr b}, {jlist (js j)}]"
  | .trade a i m b j n => s!"[\"trade\", {jstr a}, {jlist (js i)}, {m.j}, {jstr b}, {jlist (js j)}, {n.j}]"
  | .seq s t => s!"[\"seq\", {", ".intercalate ((St.seq s t).parts.map (St.j D))}]"
  | .when c s => s!"[\"when\", {c.j}, {s.j D}]"
  | .let x e s => s!"[\"let\", {jstr x}, {e.j}, {s.j D}]"
  | .each u x n s => s!"[\"each\", {u}, {jstr x}, {n.j}, {s.j D}]"
  | .once o a i c s => s!"[\"once\", {o}, {jstr a}, {jlist (js i)}, {c.j}, {s.j D}]"
  | .given f l _ _ s => s!"[\"given\", {jstr f}, {jlist (js l)}, {s.j D}]"
  | .lend a n s => s!"[\"lend\", {jstr a}, {n}, {s.strung D a}, {s.j D}]"
mutual
def Jo.j : Jo → String
  | .go n b g => s!"[\"go\", {jstr n}, {b}, {jlist (js g)}]"
  | .each x n body => s!"[\"each\", {jstr x}, {n.j}, {jlist (jos body)}]"
  | .round body => s!"[\"round\", {jlist (jos body)}]"
  | .cross p => s!"[\"cross\", {jstr p}]"
def jos : List Jo → List String | [] => [] | j :: l => j.j :: jos l
end
def regsJ (p : Place) : Layout → List (List Int) → List String
  | [], _ => []
  | (r, n) :: l, cs =>
    s!"\{\"name\": {jstr r.name}, \"key\": \"{nestName r.name}\", \"type\": {jstr r.type}, \"from\": \"{r.ring.lo}\", \"numbers\": \"{r.ring.m}\", \"index\": {jlist (r.index.map jstr)}, \"laid\": {jlist ((cs.headD []).map toString)}, \"own\": {decide (n ≠ [])}, \"lent\": {p.lent.contains r.name}, \"on\": {match p.ports.lookup r.name with | some port => jstr port | none => "null"}, \"nest\": {p.nests.contains r.name}, \"clock\": {match r.clock with | some (z, e) => s!"[\"{z}\", {e.j}]" | none => "null"}}" :: regsJ p l cs.tail
def Place.j (p : Place) : String :=
  let fns := p.fns.map fun f => s!"\{\"name\": {jstr f.name}, \"args\": {jlist (f.args.map jstr)}, \"body\": {f.body.j}}"
  s!"\{\"name\": {jstr p.name}, \"key\": \"{nestName p.name}\", \"closed\": {p.closed}, \"nested\": {p.nested}, \"open\": {jlist ((p.tables.map (·.name) ++ p.looks.map (·.name)).map jstr)},\n  \"registers\": {jlist (regsJ p p.regs p.counts)},\n  \"fns\": {jlist fns}}"
def Law.j (l : Law) : String :=
  s!"\{\"name\": {jstr l.name}, \"world\": {jstr l.place.name}, \"named\": {l.named}, \"given\": {jlist (l.params.map jstr)},\n  \"step\": {l.step.j l.place.decl},\n  \"back\": {l.step.back.j l.place.decl}}"
def Journey.j (j : Journey) : String := s!"\{\"name\": {jstr j.name}, \"steps\": {jlist (jos j.steps)}}"
/-- a program, said to the machine: to the file GLEAN_SAID names, or out -/
def said (worlds : List Place) (laws : List Law) (journeys : List Journey) : IO Unit := do
  for p in worlds do
    if let some m := p.wrong then throw (IO.userError m)
  for l in laws do
    if let some m := l.place.shut l.step l.named then throw (IO.userError m)
  let text := s!"\{\"glean\": {jstr version},\n \"worlds\": {jlist (worlds.map Place.j)},\n \"laws\": {jlist (laws.map Law.j)},\n \"journeys\": {jlist (journeys.map Journey.j)}}\n"
  match ← IO.getEnv "GLEAN_SAID" with
  | some path => IO.FS.writeFile path text
  | none => IO.print text

/-! ### all of a program, said in c

the worlds, the laws and the journeys of a file as one program in c that needs nothing but a compiler. it goes on every journey
the plain way, with no page and no bank: each law it prints is called, the cursor steps by the same printed law, and what
everything stands at is worked out from the whole of every world each time. it says the line the machine says, so the two can be
held against each other. -/

def nowhere : Place := ⟨"", [], [], [], [], false, false, [], []⟩
/-- the laid registers of a world: where each begins, in bytes, and how many places it has -/
def laidAt : Layout → List (List Int) → Nat → List (Reg × Nat × Nat)
  | [], _, _ => []
  | (r, n) :: rest, cs, off =>
    if n == [] then laidAt rest cs.tail off
    else let cells := ((cs.headD []).foldl (· * ·) 1).toNat; (r, off, cells) :: laidAt rest cs.tail (off + cells * r.octets)
mutual
partial def Jo.c (laws : List Law) (d : String) (back : Bool) (k : Nat) : Jo → String
  | .go n b g => match laws.find? (·.name == n) with
    | some l => s!"{d}{n}{if b != back then "_back" else ""}(&glean_w_{l.place.name}{String.join (g.map fun e => s!", (int64_t)({bare (e.c nowhere [])})")}); glean_stepped({if back then 1 else 0});\n"
    | none => ""
  | .each x n body =>
    let x := if x == "" then s!"times{k}" else x
    if back then s!"{d}for (int64_t {cname x} = (int64_t)({bare (n.c nowhere [])}); {cname x}-- > 0;) \{\n{jocs laws (d ++ "    ") back (k + 1) body.reverse}{d}}\n"
    else s!"{d}for (int64_t {cname x} = 0, end{k} = (int64_t)({bare (n.c nowhere [])}); {cname x} < end{k}; {cname x}++) \{\n{jocs laws (d ++ "    ") back (k + 1) body}{d}}\n"
  | .cross p => s!"{d}glean_cross_{p}({if back then 1 else 0});\n"
  | .round body => s!"{d}\{\n{d}    const uint64_t was{k} = glean_m.root[0];\n{jocs laws (d ++ "    ") back (k + 1) (if back then body.reverse else body)}{d}    glean_lost += glean_m.root[0] != was{k};\n{d}}\n"
partial def jocs (laws : List Law) (d : String) (back : Bool) (k : Nat) : List Jo → String
  | [] => "" | j :: l => j.c laws d back k ++ jocs laws d back k l
end
/-- the registers of a program that stand on a port: the port, the world and the register -/
def onPorts (worlds : List Place) : List (String × String × String) :=
  (worlds.map fun p => p.ports.map fun (a, port) => (port, p.name, a)).flatten
/-- a port of the plain program. what goes out is written whole to the file that stands for the device. what comes in is read a
plane at a time and laid forty-eight bytes at a step, as the machine lays it, and on the way back the plane before is laid again -/
def portC : String × String × String → String
  | ("touch", w, a) =>
    s!"static FILE *glean_dev_touch; static long glean_touch_planes, glean_touch_crossed;\n"
    ++ s!"static void glean_cross_touch(int back) \{\n    unsigned char *at = (unsigned char *)glean_w_{w}.{a}, to[sizeof glean_w_{w}.{a}];\n"
    ++ "    const long d = back ? --glean_touch_crossed : glean_touch_crossed++;\n"
    ++ "    memset(to, 0, sizeof to);\n"
    ++ "    for (long s = 0; s < (long)(sizeof to / 256); s++) {\n        const long want = (back ? d - 1 : d) - s, has = want < glean_touch_planes ? want : glean_touch_planes - 1;\n"
    ++ "        if (want >= 0 && has >= 0 && (fseek(glean_dev_touch, has * 256, SEEK_SET) || fread(to + s * 256, 1, 256, glean_dev_touch) != 256)) { fprintf(stderr, \"touch can not be read\\n\"); exit(1); }\n    }\n"
    ++ "    const size_t spans = (sizeof to + 47) / 48;\n    for (size_t s = 0; s < spans; s++) {\n        const size_t off = (back ? spans - 1 - s : s) * 48, n = sizeof to - off < 48 ? sizeof to - off : 48;\n        if (!memcmp(at + off, to + off, n)) continue;\n"
    ++ "        memcpy(at + off, to + off, n);\n        glean_stepped(back);\n    }\n}\n"
  | (port, w, a) =>
    s!"static FILE *glean_dev_{port};\nstatic void glean_cross_{port}(int back) \{\n    (void)back;\n"
    ++ s!"    if (glean_dev_{port} && fwrite(glean_w_{w}.{a}, 1, sizeof glean_w_{w}.{a}, glean_dev_{port}) != sizeof glean_w_{w}.{a}) \{ fprintf(stderr, \"{port} can not be written\\n\"); exit(1); }\n}\n"
/-- what the plain program asks of the system it stands on to open what it writes without emptying it: whether a file is
there, and a file emptied once it is open. a device that has no length is written as it is -/
def portsHost : String :=
  "#if defined(_WIN32)\n#include <io.h>\n#define glean_there(path) (!_access((path), 0))\n#define glean_empty(f) ((void)(_chsize(_fileno(f), 0) && (clearerr(f), 0)))\n"
  ++ "#else\n#include <unistd.h>\n#define glean_there(path) (!access((path), F_OK))\n#define glean_empty(f) ((void)(ftruncate(fileno(f), 0) && (clearerr(f), 0)))\n#endif\n"
/-- before every other line of a plain program that stands on a port: the names above are asked of the system by this -/
def portsTop : String := "#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)\n#define _POSIX_C_SOURCE 200809L\n#endif\n"
/-- how the plain program is told what stands for each device: --light FILE, --sound FILE and --touch FILE, as the machine is told.
the whole request is read before a file is touched, so a request that is refused leaves every file as it stood and makes none.
then the glass is opened and measured, and only then what the program writes. every file it writes is opened as it stands, and
made where it is not there, before any of them is emptied, and a file made for a request that is then refused is taken away -/
def portsMain (on : List (String × String × String)) : String :=
  let which := String.join (on.map fun (port, _, _) => s!"        if (!strcmp(argv[i], \"--{port}\")) dev = &glean_dev_{port};\n")
  let touch := on.any (·.1 == "touch")
  "    for (int i = 1; i < argc; i += 2) {\n        FILE **dev = NULL;\n"
  ++ which
  ++ "        if (!dev || i + 1 == argc) { fprintf(stderr, \"%s is not a port of this program\\n\", argv[i]); return 2; }\n"
  ++ "        for (int j = 1; j < i; j += 2) if (!strcmp(argv[j], argv[i])) { fprintf(stderr, \"%s is given two files, and a port has one device\\n\", argv[i]); return 2; }\n    }\n"
  ++ "    for (int i = 1; i < argc; i += 2) for (int j = 1; j < i; j += 2) if (!strcmp(argv[j + 1], argv[i + 1])) { fprintf(stderr, \"%s is given to %s and to %s, and a device has one port\\n\", argv[i + 1], argv[j], argv[i]); return 2; }\n"
  ++ "    int made[8] = {0};\n"
  ++ "    for (int reads = 1; reads >= 0; reads--) for (int i = 1; i < argc; i += 2) {\n        FILE **dev = NULL;\n"
  ++ which
  ++ (if touch then "        if ((dev == &glean_dev_touch) != reads) continue;\n" else "        if (reads) continue;\n")
  ++ "        made[i / 2] = !reads && !glean_there(argv[i + 1]);\n"
  ++ "        *dev = fopen(argv[i + 1], reads ? \"rb\" : \"ab\");\n"
  ++ "        if (!*dev) {\n            fprintf(stderr, \"%s can not be opened\\n\", argv[i + 1]);\n            for (int j = 1; j < i; j += 2) if (made[j / 2]) remove(argv[j + 1]);\n            return 2;\n        }\n"
  ++ (if touch then "        if (reads) { fseek(glean_dev_touch, 0, SEEK_END); const long all = ftell(glean_dev_touch); if (all % 256) { fprintf(stderr, \"touch is not a whole number of planes\\n\"); return 2; } glean_touch_planes = all / 256; }\n" else "")
  ++ "    }\n"
  ++ "    for (int i = 1; i < argc; i += 2) {\n        FILE **dev = NULL;\n"
  ++ which
  ++ (if touch then "        if (dev == &glean_dev_touch) continue;\n" else "")
  ++ "        glean_empty(*dev);\n    }\n"
def speakAll (worlds : List Place) (laws : List Law) (journeys : List Journey) : IO Unit := do
  for p in worlds do
    if let some m := p.wrong then throw (IO.userError m)
  for l in laws do
    if let some m := l.place.shut l.step l.named then throw (IO.userError m)
  let reaches := worlds.filter fun p => !p.nests.isEmpty
  let laid := worlds.filter fun p => p.regs.any (·.2 ≠ [])
  let top := "#pragma GCC diagnostic ignored \"-Wunused-function\"\n" ++ (if reaches.isEmpty then "" else "#define GLEAN_NEST_HERE\n#include \"nest.h\"\n")
  let said := String.join (worlds.map fun p => p.print ++ (if p.nested then s!"_Static_assert(sizeof({p.name}) <= 4096, \"nested cursor exceeds 4096 bytes\");\n" else "")
    ++ String.join ((laws.filter (·.place.name == p.name)).map Law.print))
  let stands := String.join (laid.map fun p =>
    s!"static {p.name} glean_w_{p.name};\nstatic uint64_t glean_stand_{p.name}(void) \{\n    const unsigned char *p = (const unsigned char *)&glean_w_{p.name}; uint64_t h = 0;\n"
    ++ String.join ((laidAt p.regs p.counts 0).map fun (r, off, cells) =>
      s!"    for (size_t i = 0; i < {cells}; i++) \{ uint{r.octets * 8}_t v; memcpy(&v, p + {off} + i * {r.octets}, {r.octets}); if (v) h ^= glean_fold64(glean_fold64(UINT64_C({nestName p.name}), {off} + i * {r.octets}), v); }\n")
    ++ "    return h;\n}\n")
  let standing := s!"static uint64_t glean_standing(void) \{ return {if reaches.isEmpty then "0" else "glean_nest_settle(glean_n)"}{String.join (laid.map fun p => s!" ^ glean_stand_{p.name}()")}; }\n"
  let on := onPorts worlds
  let crossings := String.join (on.map portC)
  let goes := String.join (journeys.map fun j =>
    s!"static int glean_journey_{j.name}(void) \{\n    glean_count = 0; glean_lost = 0;{if on.any (·.1 == "touch") then " glean_touch_crossed = 0;" else ""}\n{jocs laws "    " false 0 j.steps}    const uint64_t seen = glean_m.seen[0], count = glean_count;\n{jocs laws "    " true 0 j.steps.reverse}"
    ++ s!"    const int ok = !glean_lost && !glean_m.root[0] && !glean_m.clock[0] && !glean_m.seen[0] && !glean_standing(){if reaches.isEmpty then "" else " && !glean_nest_kept(glean_n)"};\n"
    ++ s!"    printf(\"{j.name}: %llu instructions, seen %016llx, %s\\n\", (unsigned long long)count, (unsigned long long)seen, ok ? \"returned\" : \"LOST\");\n    return !ok;\n}\n")
  let main := (if on.isEmpty then "int main(void) {\n    int bad = 0;\n" else "int main(int argc, char **argv) {\n    int bad = 0;\n" ++ portsMain on) ++ (if reaches.isEmpty then "" else "    glean_n = glean_nest_new();\n" ++ String.join (reaches.map fun p => s!"    glean_nest_bind(&glean_w_{p.name}, glean_n);\n"))
    ++ String.join (journeys.map fun j => s!"    bad |= glean_journey_{j.name}();\n") ++ "    return bad;\n}\n"
  IO.print ((if on.isEmpty then "" else portsTop) ++ top ++ head ++ said ++ "#include \"glean_machine.inc\"\n#include <stdio.h>\n#include <string.h>\n"
    ++ "static uint64_t glean_fold64(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }\n"
    ++ stands ++ "static glean_machine glean_m; static uint64_t glean_count; static int glean_lost;\n" ++ (if reaches.isEmpty then "" else "static glean_nest *glean_n;\n")
    ++ standing
    ++ "static void glean_stepped(int back) {\n    const uint64_t delta = glean_standing() ^ glean_m.root[0];\n    if (back) glean_step_back(&glean_m, (int64_t)delta); else { glean_step(&glean_m, (int64_t)delta); glean_count++; }\n}\n"
    ++ (if on.isEmpty then "" else "#include <stdlib.h>\n" ++ portsHost) ++ crossings ++ goes ++ main)

/-- Link the laws a journey calls, and the places they live in. A part used inside
a local law was already expanded and checked in that law's own world. -/
def linked (mode : Nat) (localPlaces : List Place) (localLaws : List Law)
    (journeys : List Journey) (references : List (List Law)) : IO Unit := do
  let laws := references.flatten.foldl (fun ls l =>
    if ls.any (fun x => x.name == l.name) then ls else ls ++ [l]) localLaws
  let places := laws.foldl (fun ps l =>
    if ps.any (fun p => p.name == l.place.name) then ps else ps ++ [l.place]) localPlaces
  if mode == 1 then said places laws journeys
  else if mode == 2 then speakAll places laws journeys
  else
    for p in places do
      let here := laws.filter (·.place.name == p.name)
      unless here.isEmpty do speak "" p here

end glean
