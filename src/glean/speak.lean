import Lean
import glean.step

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
structure Place where
  name : String
  regs : List (Reg × List String)                      -- with the sizes, where glean lays the memory out
  tables : List Table
  looks : List Look
deriving Repr, Inhabited
def Place.decl (p : Place) : Decl := p.regs.map (·.1)
def Place.look (p : Place) (f : String) : Look := (p.looks.find? (·.name == f)).getD ⟨f, [], f ++ "?", [], []⟩
def St.with (p : Place) (f : String) (args : List Ex) (s : St) : St := .given f args (p.look f).reads (p.look f).makes s

def machine : String → Option (Ring × String)
  | "i8" => some (⟨-2 ^ 7, 2 ^ 8⟩, "int8_t") | "i16" => some (⟨-2 ^ 15, 2 ^ 16⟩, "int16_t") | "i32" => some (⟨-2 ^ 31, 2 ^ 32⟩, "int32_t") | "i64" => some (⟨-2 ^ 63, 2 ^ 64⟩, "int64_t")
  | "u8" => some (⟨0, 2 ^ 8⟩, "uint8_t") | "u16" => some (⟨0, 2 ^ 16⟩, "uint16_t") | "u32" => some (⟨0, 2 ^ 32⟩, "uint32_t") | "u64" => some (⟨0, 2 ^ 64⟩, "uint64_t") | _ => none

/-! ### in c -/

def ops : List String := ["*", "/", "%", "+", "-", "<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||"]
/-- `$b` in a place is the b it is asked for -/
def fill (f : String) (names vals : List String) : String :=
  ((names.zip vals).mergeSort (fun a b => a.1.length ≥ b.1.length)).foldl (fun s (n, v) => s.replace s!"${n}" v) f
abbrev Said := List (String × String)
def saying (p : Place) (f : String) (i : List String) : String :=
  match f, i with
  | "-", [a] | "!", [a] | "~", [a] => s!"({f}{a})" | "?", [c, a, b] => s!"({c} ? {a} : {b})"
  | _, _ => match ops.contains f, i with
    | true, [a, b] => s!"({a} {f} {b})"
    | _, _ => match p.tables.find? (·.name == f) with | some t => fill t.place t.index i | none => s!"{f}({", ".intercalate i})"
mutual
def Ex.c (p : Place) (n : Said) : Ex → String
  | .num k => if k < 0 then s!"({k})" else if k < 2147483648 then toString k else s!"INT64_C({k})"
  | .var x => (n.lookup x).getD x | .at a i => let r := p.decl.reg a; fill r.place r.index (cs p n i) | .seen f i => saying p f (cs p n i)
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
    | _ => s!"glean_true((int64_t)({e}) == (int32_t)({e})); {at_} = ({r.type})glean_round({at_}, {if o == .sub then "-" else ""}({e}), {r.ring.lo}, {r.ring.m});"

/-- without the brackets that stand round all of it -/
def bare (s : String) : String :=
  let l := s.toList
  let rec go (d : Nat) : List Char → Bool
    | [] => false | [')'] => d == 1 | '(' :: r => go (d + 1) r | ')' :: r => d > 1 && go (d - 1) r | _ :: r => d > 0 && go d r
  if l.head? == some '(' && go 0 l then String.ofList (l.drop 1).dropLast else s

def Look.c (l : Look) (args : List String) : String := fill l.call l.index (args.map bare) ++ ";"
def St.c (p : Place) (names : Said) (d : String) (k : Nat) : St → String
  | .skip => ""
  | .act o a i e => let r := p.decl.reg a; s!"{d}{r.change o (fill r.place r.index (cs p names i)) (e.c p names)}\n"
  | .swap a i b j => let r := p.decl.reg a; let q := p.decl.reg b; s!"{d}GLEAN_SWAP({r.type}, {fill r.place r.index (cs p names i)}, {fill q.place q.index (cs p names j)});\n"
  | .trade a i m b j o => let r := p.decl.reg a; let q := p.decl.reg b
      s!"{d}GLEAN_TRADE({r.type}, {fill r.place r.index (cs p names i)}, {m.c p names}, {q.type}, {fill q.place q.index (cs p names j)}, {o.c p names});\n"
  | .seq s t => s.c p names d k ++ t.c p names d k
  | .when c s => s!"{d}if ({bare (c.c p names)}) \{\n{s.c p names (d ++ "    ") k}{d}}\n"
  | .let x e s => s!"{d}\{\n{d}    const __auto_type {x} = {e.c p names};\n{s.c p names (d ++ "    ") k}{d}}\n"
  | .each true x e s => s!"{d}for (int32_t {x} = 0, end{k} = (int32_t)({e.c p names}); {x} < end{k}; {x}++) \{\n{s.c p names (d ++ "    ") (k + 1)}{d}}\n"
  | .each false x e s => s!"{d}for (int32_t {x} = (int32_t)({e.c p names}); {x}-- > 0;) \{\n{s.c p names (d ++ "    ") (k + 1)}{d}}\n"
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
  | .lend a n s => let r := p.decl.reg a; s!"{d}\{\n{d}    {r.type} {a}[{n}] = \{ 0 };\n{s.c p names (d ++ "    ") k}{String.join ((List.range n).map fun j => s!"{d}    glean_true({a}[{j}] == 0);\n")}{d}}\n"
/-- a step, out and back -/
def St.print (s : St) (p : Place) (name args : String) : String :=
  s!"static void {name}({args}) \{\n{s.c p [] "    " 0}}\nstatic void {name}_back({args}) \{\n{s.back.c p [] "    " 0}}\n"

/-- the memory of a world that glean lays out itself: every byte of it belongs to a register -/
def Place.print (p : Place) : String :=
  let own := p.regs.filter (·.2 ≠ [])
  if own.isEmpty then "" else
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
      let r := p.decl.reg a; let line := r.change o (fill r.place r.index (cs p [] i)) (e.c p [])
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
  | .when c s => (s.loses p).orElse fun _ => (meets s.writes c.reads).map fun x => s!"when {c.c p []}: {x} is changed inside, so the way back could not tell whether it was so"
  | .let x e s => (s.loses p).orElse fun _ => (meets s.writes e.reads).map fun y => s!"let {x} = {e.c p []}: {y} is changed inside, so the way back would find another {x}"
  | .each _ x n s => (s.loses p).orElse fun _ => (meets s.writes n.reads).map fun y => s!"each {x} < {n.c p []}: {y} is changed inside, so the way back would not know how many"
  | .once _ a i _ s => (s.loses p).orElse fun _ =>
      if !p.decl.clocked a then some s!"{a} has no clock, so it can not be struck"
      else if s.writes.contains a then some s!"{a} is struck and then changed"
      else if (readss i ++ p.decl.reads a).contains a then some s!"the clock of {a} reads {a}"
      else (meets s.writes (readss i ++ p.decl.reads a)).map fun y => s!"{y} is changed after {a} is struck by it, so the way back would not find the moment"
  | .given f l R ts s => (s.loses p).orElse fun _ =>
      if let some y := meets s.writes (readss l) then some s!"{f} is asked with {y}, which is changed before it is asked again"
      else if let some y := s.stirs p.decl f R then some y
      else if !(R.all fun b => apart (p.decl.sees b) ts) then some s!"a clock of what {f} is handed reads a table {f} makes" else none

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
syntax "do " ident (" with " (ident " = " ident),+)? : gst
syntax &"undo " ident (" with " (ident " = " ident),+)? : gst
syntax &"borrow " ident noWs "[" num "]" gst : gst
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
  | `(st! $_p do $q) => `($q)
  | `(st! $_p do $q with $[$a = $b],*) => do
      let l : Array (TSyntax `term) ← (a.zip b).mapM fun (x, y) => `(($(quote (toString x.getId)), $(quote (toString y.getId))))
      `(St.named (fun x => (List.lookup x [$l,*]).getD x) $q)
  | `(st! $p undo $q $[with $[$a = $b],*]?) => match a, b with
    | some a, some b => `(St.back (st! $p do $q with $[$a = $b],*))
    | _, _ => `(St.back $q)
  | `(st! $p borrow $a[$n] $s) => `(St.lend $(quote (toString a.getId)) $n (st! $p $s))

syntax gsize := ident (" < " gex:51)?
syntax gclock := &" struck" &" at " gex &" from " "-"? num
syntax greg := atomic(ident noWs "[") gsize,* "]" " : " gty (&" is " str)? (gclock)?
syntax gtable := atomic(ident noWs "(") ident,* ")" &" is " str (&" all " str)?
syntax glook := atomic(ident noWs "(") ident,* ")" &" is " str (&" of " ident,+)? &" makes " ident,+
syntax ident : gty
syntax "-"? num "..<" num (&" as " ident)? : gty
syntax (docComment)? "world " ident " where" &" registers" (ppLine colGt greg)* (&" tables" (ppLine colGt gtable)*)? (&" looks" (ppLine colGt glook)*)? : command
syntax (docComment)? "law " ident " of " ident str gst : command

instance : Lean.Quote Int where
  quote | .ofNat n => Lean.Syntax.mkCApp ``Int.ofNat #[Lean.quote n] | .negSucc n => Lean.Syntax.mkCApp ``Int.negSucc #[Lean.quote n]
open Lean Elab Command in
elab_rules : command
  | `($[$_:docComment]? world $w:ident where registers $[$rs:greg]* $[tables $[$ts:gtable]*]? $[looks $[$ls:glook]*]?) => do
    let str (x : Ident) : TSyntax `term := quote (toString x.getId)
    let mut regs : Array (TSyntax `term) := #[]
    for r in rs do
      let `(greg| $a:ident[$is:gsize,*] : $ty:gty $[is $pl:str]? $[$ck:gclock]?) := r | throwErrorAt r "a register is written  name[places] : numbers"
      let mut names : Array (TSyntax `term) := #[]; let mut sizes : Array (TSyntax `term) := #[]; let mut plain := ""
      for i in is.getElems do
        let `(gsize| $x:ident $[< $n:gex]?) := i | throwErrorAt i "a place is a name, or a name and how many there are"
        names := names.push (str x); plain := plain ++ s!"[${x.getId}]"
        if let some n := n then sizes := sizes.push (← `(Ex.c ⟨"", [], [], []⟩ [] (ex! $n)))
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
      let place : TSyntax `term := match pl with | some p => ⟨p.raw⟩ | none => quote (s!"w->{a.getId}" ++ plain)
      let own : TSyntax `term ← if pl.isSome then `([]) else `([$sizes,*])
      regs := regs.push (← `((Reg.mk $(str a) $ring [$names,*] $clock $(quote type) $place, $own)))
    let mut tabs : Array (TSyntax `term) := #[]
    for t in ts.getD #[] do
      let `(gtable| $a:ident($is:ident,*) is $pl:str $[all $all:str]?) := t | throwErrorAt t "a table is written  name(places) is \"place in c\""
      tabs := tabs.push (← `(Table.mk $(str a) [$(is.getElems.map str),*] $pl $(match all with | some x => (⟨x.raw⟩ : TSyntax `term) | none => quote "")))
    let mut looks : Array (TSyntax `term) := #[]
    for l in ls.getD #[] do
      let `(glook| $a:ident($is:ident,*) is $call:str $[of $rd:ident,*]? makes $mk:ident,*) := l | throwErrorAt l "a look is written  name(arguments) is \"call in c\" of registers makes tables"
      looks := looks.push (← `(Look.mk $(str a) [$(is.getElems.map str),*] $call [$((rd.map (·.getElems)).getD #[] |>.map str),*] [$(mk.getElems.map str),*]))
    elabCommand (← `(def $w : Place := ⟨$(str w), [$regs,*], [$tabs,*], [$looks,*]⟩))

/-- what `law` writes under a name: the step, and its c -/
structure Law where
  name : String
  place : Place
  args : String
  step : St
def Law.print (l : Law) : String := l.step.print l.place l.name l.args
/-- a whole file of c: what stands above it, the memory, and the laws -/
def speak (above : String) (p : Place) (laws : List Law) : IO Unit := IO.print (head ++ above ++ p.print ++ String.join (laws.map Law.print))

open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? law $n:ident of $w:ident $args:str $s:gst) => do
    let said := mkIdentFrom n (n.getId ++ `c)
    elabCommand (← `(def $n : St := st! $w $s))
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(St.loses $w $n)) (some (mkApp (mkConst ``Option [.zero]) (mkConst ``String)))
      unsafe evalExpr (Option String) (mkApp (mkConst ``Option [.zero]) (mkConst ``String)) (← instantiateMVars e)
    match why with
    | some m => throwErrorAt s "this law would lose something\n  {m}"
    | none =>
      elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `loses_nothing)) : St.ok (Place.decl $w) $n = true := by decide +kernel))
      elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `returns)) (L : Looks) (r : Names) (t : Tables) (v : World) (f : (Place.decl $w).fits v) (h : St.sound (Place.decl $w) L r t $n v) :
        St.run (Place.decl $w) L r t (St.back $n) (St.run (Place.decl $w) L r t $n v) = v := returns _ L $n $(mkIdentFrom n (n.getId ++ `loses_nothing)) r t v f h))
      elabCommand (← `(def $said : Law := ⟨$(quote (toString n.getId)), $w, $args, $n⟩))

end glean
