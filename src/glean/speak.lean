import Lean.Elab.Command
import Lean.Meta.Eval
import glean.protocol
import glean.opt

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
  soa : Bool := false                                    -- opt-in structure-of-arrays transposition for 2d registers
  shared : List (Reg × List String) := []                -- opt-in immutable shared N4 slabs (read-only across 100M+ agents, 0 B per-agent copy)
deriving Repr, Inhabited
def Place.sharedNames (p : Place) : List String := p.shared.map (·.1.name)
def Place.decl (p : Place) : Decl := (p.regs ++ p.shared).map (·.1)
/-- a wire: it is nothing before it is borrowed and nothing after, so it is laid where it is borrowed and nowhere else -/
def Place.lent (p : Place) : List String := (p.regs.filter fun (r, n) => n = [] && r.place == r.name ++ String.join (r.index.map (s!"[${·}]"))).map (·.1.name)
/-- the registers of the nest, in the order they are written: one address each and no extent. the cursor reaches them and does not hold them -/
def Place.nests (p : Place) : List String := if p.nested then (p.regs.filter (·.2 == [])).map (·.1.name) else []
/-- the number a register of the nest is known by: its name, folded. a register of that name is the same register in every world that reaches the same nest -/
def nestName (s : String) : Nat := s.foldl (fun h c => ((h ^^^ c.toNat) * 1099511628211) % 18446744073709551616) 14695981039346656037
/-- how a register is read: where it is laid, or through the cursor where it is of the nest -/
def Place.read (p : Place) (r : Reg) : String :=
  match p.nests.contains r.name, r.index with
  | true, [x] => s!"(({r.type})glean_nest_get(w, UINT64_C({nestName r.name}), (uint64_t)(${x})))"
  | _, _ => r.place
def Place.look (p : Place) (f : String) : Look := (p.looks.find? (·.name == f)).getD ⟨f, [], f ++ "?", [], []⟩
def St.with (p : Place) (f : String) (args : List Ex) (s : St) : St := .given f args (p.look f).reads (p.look f).makes s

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

/-! ### in c -/

def ops : List String := ["*", "/", "%", "+", "-", "<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||"]
/-- for numbers with thirty-two bits after the point: their product, their quotient, a root, a logarithm, the long side of a corner and the root of a product, exact and printed here.
for numbers the way a machine holds them, a single as its thirty-two bits with the sign carried up and a double as its sixty-four: a sum, a difference, a product, a quotient,
what is left, which of two is more, a product and a sum made at once, a root, and each kind made from another. each is the one answer the standard names.
for a whole number of sixty-four bits: a sum, a difference and a product carried around at the ends, and its bits moved up or down with nothing brought in -/
def exact : List (String × Nat) := [("mulq", 2), ("divq", 2), ("sqrtq", 1), ("log2q", 1), ("hypq", 2), ("rootq", 2),
  ("addf", 2), ("subf", 2), ("mulf", 2), ("divf", 2), ("remf", 2), ("cmpf", 2), ("fmaf", 3), ("addd", 2), ("subd", 2), ("muld", 2), ("divd", 2), ("remd", 2), ("cmpd", 2), ("fmad", 3),
  ("sqrtd", 1), ("ftod", 1), ("dtof", 1), ("itof", 1), ("ltof", 1), ("itod", 1), ("ltod", 1), ("ftoi", 1), ("ftol", 1), ("dtoi", 1), ("dtol", 1),
  ("addl", 2), ("subl", 2), ("mull", 2), ("shll", 2), ("shrl", 2), ("mulhi64", 2), ("mod_add", 3), ("mod_sub", 3),
  ("rotl32", 2), ("rotr32", 2), ("rotl64", 2), ("rotr64", 2), ("clz32", 1), ("clz64", 1), ("ctz32", 1), ("ctz64", 1), ("popc32", 1), ("popc64", 1)]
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
mutual
def Ex.c (p : Place) (n : Said) (scalars : List (String × Nat) := []) (optMode : Bool := false) : Ex → String
  | .num k => if k < 0 then s!"({k})" else if k < 2147483648 then toString k else if k <= 9223372036854775807 then s!"INT64_C({k})" else s!"((int64_t)UINT64_C({k}))"
  | .var x => (n.lookup x).getD (cname x)
  | .at a i =>
      match scalars.lookup a, i with
      | some _, [.num k] => s!"{a}_{k}"
      | _, _ => let r := p.decl.reg a; fill (p.read r) r.index (cs p n scalars optMode i)
  | .seen "%" [lhs, .num m] =>
      if optMode then
        match barrettMu m with
        | some mu => s!"glean_bmod64((int64_t)({lhs.c p n scalars true}), UINT64_C({m}), UINT64_C({mu}))"
        | none => saying p "%" [lhs.c p n scalars true, (Ex.num m).c p n scalars true]
      else saying p "%" [lhs.c p n scalars false, (Ex.num m).c p n scalars false]
  | .seen f i => saying p f (cs p n scalars optMode i)
def cs (p : Place) (n : Said) (scalars : List (String × Nat) := []) (optMode : Bool := false) : List Ex → List String
  | [] => [] | e :: l => e.c p n scalars optMode :: cs p n scalars optMode l
end

def bits (r : Reg) : Bool := r.ring.m == (2 ^ r.ring.m.toNat.log2 : Nat)
def whole (r : Reg) : Bool := match ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"].filterMap machine |>.find? (·.2 == r.type) with | some (t, _) => t == r.ring | none => false
/-- a change of a register as the machine makes it: the numbers go round where the register does -/
def Reg.change (r : Reg) (o : Act) (at_ e : String) (optMode : Bool := false) : String :=
  let u := if r.type == "int64_t" || r.type == "uint64_t" then "uint64_t" else "uint32_t"
  let v := match o with | .add => s!"({u}){at_} + ({u})({e})" | .sub => s!"({u}){at_} - ({u})({e})" | .flip => s!"({u}){at_} ^ ({u})({e})" | .turn => s!"0u - ({u}){at_}"
  if whole r then s!"{at_} = ({r.type})({v});"
  else if bits r && r.ring.lo == 0 then s!"{at_} = ({r.type})(({v}) & {r.ring.m - 1}u);"
  else
    let useBarrett : Option Nat := if optMode then barrettMu r.ring.m else none
    match useBarrett, o with
    | _, .flip =>
        s!"{at_} = ({r.type})({r.ring.lo} + (int64_t)((uint64_t)((int64_t){at_} - ({r.ring.lo})) ^ (uint64_t)glean_rest((int64_t)({e}), {r.ring.m})));"
    | some mu, .turn =>
        s!"{at_} = ({r.type})glean_round_barrett(0, -(int64_t){at_}, {r.ring.lo}, {r.ring.m}, UINT64_C({mu}));"
    | some mu, _ =>
        s!"glean_true((int64_t)({e}) == (int32_t)({e})); {at_} = ({r.type})glean_round_barrett({at_}, {if o == .sub then "-" else ""}(int64_t)({e}), {r.ring.lo}, {r.ring.m}, UINT64_C({mu}));"
    | none, .turn => s!"{at_} = ({r.type})glean_round(0, -(int64_t){at_}, {r.ring.lo}, {r.ring.m});"
    | none, _ => s!"glean_true((int64_t)({e}) == (int32_t)({e})); {at_} = ({r.type})glean_round({at_}, {if o == .sub then "-" else ""}(int64_t)({e}), {r.ring.lo}, {r.ring.m});"

/-- without the brackets that stand round all of it -/
def bare (s : String) : String :=
  let l := s.toList
  let rec go (d : Nat) : List Char → Bool
    | [] => false | [')'] => d == 1 | '(' :: r => go (d + 1) r | ')' :: r => d > 1 && go (d - 1) r | _ :: r => d > 0 && go d r
  if l.head? == some '(' && go 0 l then String.ofList (l.drop 1).dropLast else s

/-- exact power-of-two exponent if `e` is a literal `2^k` with `1 <= k <= 62`. -/
def pow2Shift : Ex → Option Nat
  | .num k =>
      if k > 1 then
        let n := k.toNat
        let s := n.log2
        if s >= 1 && s <= 62 && (2 ^ s : Nat) == n then some s else none
      else none
  | _ => none

/-- whether a step contains any nested `each` loop. -/
def St.hasEach : St → Bool
  | .each .. => true
  | .seq s t => s.hasEach || t.hasEach
  | .when _ s | .let _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.hasEach
  | _ => false

mutual
/-- whether every access to borrowed wire `a` in `e` uses a constant literal index `0 <= k < n`. -/
def Ex.constWire (a : String) (n : Nat) : Ex → Bool
  | .num _ | .var _ => true
  | .at b i => constWires a n i && (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false)
  | .seen _ i => constWires a n i
def constWires (a : String) (n : Nat) : List Ex → Bool
  | [] => true | e :: l => e.constWire a n && constWires a n l
end

def St.constWire (a : String) (n : Nat) : St → Bool
  | .skip => true
  | .act _ b i e => (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) && constWires a n i && e.constWire a n
  | .swap b i c j =>
      (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      (c != a || match j with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      constWires a n i && constWires a n j
  | .trade b i m c j o =>
      (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      (c != a || match j with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      constWires a n i && constWires a n j && m.constWire a n && o.constWire a n
  | .seq s t => s.constWire a n && t.constWire a n
  | .when c s => c.constWire a n && s.constWire a n
  | .let _ e s => e.constWire a n && s.constWire a n
  | .each _ _ e s => e.constWire a n && s.constWire a n
  | .once _ b i c s => (b != a) && constWires a n i && c.constWire a n && s.constWire a n
  | .given _ l _ _ s => constWires a n l && s.constWire a n
  | .lend _ _ s => s.constWire a n

def St.hasTrade : St → Bool
  | .trade .. => true
  | .seq s t => s.hasTrade || t.hasTrade
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.hasTrade
  | _ => false

def St.hasBranch : St → Bool
  | .when .. | .once .. | .given .. => true
  | .seq s t => s.hasBranch || t.hasBranch
  | .let _ _ s | .each _ _ _ s | .lend _ _ s => s.hasBranch
  | _ => false

def St.indepCount (D : Decl) : St → Nat
  | .each _ x _ s => (if s.indep D x then 1 else 0) + s.indepCount D
  | .seq s t => s.indepCount D + t.indepCount D
  | .when _ s | .let _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.indepCount D
  | _ => 0

def Look.c (l : Look) (args : List String) : String := fill l.call l.index (args.map bare) ++ ";"
def placeAt (p : Place) (names : Said) (scalars : List (String × Nat)) (optMode : Bool) (a : String) (i : List Ex) : String :=
  match scalars.lookup a, i with
  | some _, [.num k] => s!"{a}_{k}"
  | _, _ => let r := p.decl.reg a; fill r.place r.index (cs p names scalars optMode i)

def tradeC (r q : Reg) (aAt bAt mS nS : String) (m eN : Ex) (optMode : Bool := false) : String :=
  if !optMode then
    s!"GLEAN_TRADE({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS});"
  else
  let fitA : Bool :=
    match m, eN with
      | .num mv, .num nv => tradeSideFits r.ring mv nv
      | _, _ => false
  let fitB : Bool :=
    match m, eN with
      | .num mv, .num nv => tradeSideFits q.ring nv mv
      | _, _ => false
  let suf := if fitA && fitB then "_FAB" else if fitA then "_FA" else if fitB then "_FB" else ""
  match m.posLit && eN.posLit, pow2Shift m, pow2Shift eN with
  | true, some km, some kn =>
      s!"GLEAN_TRADE_P2B{suf}({r.type}, {aAt}, {km}u, {mS}, {q.type}, {bAt}, {kn}u, {nS});"
  | true, some km, none =>
      s!"GLEAN_TRADE_P2L{suf}({r.type}, {aAt}, {km}u, {mS}, {q.type}, {bAt}, {nS});"
  | true, none, some kn =>
      s!"GLEAN_TRADE_P2R{suf}({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {kn}u, {nS});"
  | true, none, none =>
      s!"GLEAN_TRADE_POS{suf}({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS});"
  | false, _, _ =>
      s!"GLEAN_TRADE({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS});"

mutual
private def cseCount (target : Ex) : Ex → Nat
  | .num k => if (Ex.num k).eqSyn target then 1 else 0
  | .var y => if (Ex.var y).eqSyn target then 1 else 0
  | .at a i => if (Ex.at a i).eqSyn target then 1 else 0
  | .seen f i =>
      if (Ex.seen f i).eqSyn target then 1
      else if cseSafeOp f then cseCounts target i else 0
termination_by e => sizeOf e
private def cseCounts (target : Ex) : List Ex → Nat
  | [] => 0 | e :: l => cseCount target e + cseCounts target l
termination_by l => sizeOf l
end

mutual
private def cseCollect : Ex → List Ex
  | .seen f i =>
      if cseSafeOp f then
        let self := if (Ex.seen f i).isPureSafe then [Ex.seen f i] else []
        self ++ cseCollects i
      else []
  | .at _ i => cseCollects i
  | _ => []
private def cseCollects : List Ex → List Ex
  | [] => [] | e :: l => cseCollect e ++ cseCollects l
end

mutual
private def cseReplace (target : Ex) (x : String) : Ex → Ex
  | .num k => if (Ex.num k).eqSyn target then .var x else .num k
  | .var y => if (Ex.var y).eqSyn target then .var x else .var y
  | .at a i => if (Ex.at a i).eqSyn target then .var x else .at a i
  | .seen f i =>
      if (Ex.seen f i).eqSyn target then .var x
      else if cseSafeOp f then .seen f (cseReplaces target x i) else .seen f i
termination_by e => sizeOf e
private def cseReplaces (target : Ex) (x : String) : List Ex → List Ex
  | [] => [] | e :: l => cseReplace target x e :: cseReplaces target x l
termination_by l => sizeOf l
end

private def cseDedup : List Ex → List Ex
  | [] => []
  | e :: rest =>
      let tail := cseDedup rest
      if tail.any (·.eqSyn e) then tail else e :: tail

/-- find next fresh `_glean_c{idx}` identifier not colliding with `used` or `cur`. -/
private def cseFreshName (used : List String) (cur : Ex) (startIdx : Nat) : Option (String × Nat) :=
  let rec scan (tries idx : Nat) : Option (String × Nat) :=
    match tries with
    | 0 => none
    | t + 1 =>
        let nm := s!"_glean_c{idx}"
        if used.contains nm || cur.hasVar nm then scan t (idx + 1)
        else some (nm, idx + 1)
  scan 64 startIdx

/-- bottom-up DAG common-subexpression hoisting for pure `fns` & statement expressions
    (proved sound by `glean.cse_subst_val`). -/
private def cseHoist (e : Ex) (used : List String) : List (String × Ex) × Ex :=
  let rec go (fuel : Nat) (cur : Ex) (idx : Nat) (binds : List (String × Ex)) : List (String × Ex) × Ex :=
    match fuel with
    | 0 => (binds.reverse, cur)
    | fuel' + 1 =>
        let cands := (cseDedup (cseCollect cur)).filter fun sub => cseSize sub >= 3 && cseCount sub cur >= 2
        let best := cands.foldl (fun acc sub =>
          match acc with
          | none => some sub
          | some b => if cseSize sub < cseSize b then some sub else some b) none
        match best with
        | none => (binds.reverse, cur)
        | some sub =>
            match cseFreshName used cur idx with
            | none => (binds.reverse, cur)
            | some (name, nextIdx) =>
                go fuel' (cseReplace sub name cur) nextIdx ((name, sub) :: binds)
  go 24 e 0 []

/-- choose `int32_t` vs `int64_t` for a hoisted CSE binding using kernel-proved `AbsVal.fitsI32`
    guarded by `noWideI32Risk` across all downstream expressions (never overflows `i32 * i32`). -/
private def cseEmitBinds (p : Place) (names : Said) (scalars : List (String × Nat)) (env : AbsEnv)
    (binds : List (String × Ex)) (tailExs : List Ex) (pfx sep : String) : String × AbsEnv :=
  let rec go (bs : List (String × Ex)) (curEnv : AbsEnv) (acc : String) : String × AbsEnv :=
    match bs with
    | [] => (acc, curEnv)
    | (nm, ex) :: rest =>
        let av := ex.absVal p.decl curEnv
        let nextEnv := (nm, av) :: curEnv
        let remExs := rest.map (·.2) ++ tailExs
        let narrow := av.fitsI32 && remExs.all (fun e => e.noWideI32Risk nm p.decl nextEnv)
        let decl := if narrow then
          s!"{pfx}const int32_t {nm} = (int32_t)({bare (ex.c p names scalars true)});{sep}"
        else
          s!"{pfx}const int64_t {nm} = {bare (ex.c p names scalars true)};{sep}"
        go rest nextEnv (acc ++ decl)
  go binds env ""

private def stAtomicExs : St → List Ex
  | .act _ _ i e => e :: i
  | .swap _ i _ j => i ++ j
  | .trade _ i m _ j n => m :: n :: i ++ j
  | _ => []

private def isAtomicSt : St → Bool
  | .act .. | .swap .. | .trade .. => true
  | _ => false

/-- collect pure CSE subexpressions shared `>= 2` times across a straight-line run of atomic statements,
    strictly invariant w.r.t. every register written anywhere in the run (never crosses writes to reads!). -/
private def cseHoistBlock (stmts : List St) (used : List String) (startIdx : Nat) : List (String × Ex) × List St :=
  let allWrites := (stmts.map St.writes).flatten
  let rec go (fuel idx : Nat) (cur : List St) (binds : List (String × Ex)) : List (String × Ex) × List St :=
    match fuel with
    | 0 => (binds.reverse, cur)
    | fuel' + 1 =>
        let exs := (cur.map stAtomicExs).flatten
        let allCands := cseDedup ((exs.map cseCollect).flatten)
        let cands := allCands.filter fun sub =>
          cseSize sub >= 3 && apart allWrites sub.reads &&
          (exs.foldl (fun n e => n + cseCount sub e) 0) >= 2
        let best := cands.foldl (fun acc sub =>
          match acc with
          | none => some sub
          | some b => if cseSize sub < cseSize b then some sub else some b) none
        match best with
        | none => (binds.reverse, cur)
        | some sub =>
            let usedNow := used ++ binds.map (·.1) ++ (cur.map St.allNames).flatten
            let rec pick (tries j : Nat) : Option (String × Nat) :=
              match tries with
              | 0 => none
              | t + 1 =>
                  let nm := s!"_glean_bc{j}"
                  if usedNow.contains nm then pick t (j + 1) else some (nm, j + 1)
            match pick 64 idx with
            | none => (binds.reverse, cur)
            | some (nm, nextIdx) =>
                let cur' := cur.map (fun st => st.substEx sub nm)
                go fuel' nextIdx cur' ((nm, sub) :: binds)
  go 8 startIdx stmts []

/-- split flat statements into maximal straight-line runs of atomic statements vs non-atomic statements. -/
private def splitAtomicRuns : List St → List (Bool × List St)
  | [] => []
  | s :: rest =>
      if isAtomicSt s then
        match splitAtomicRuns rest with
        | (true, run) :: tail => (true, s :: run) :: tail
        | other => (true, [s]) :: other
      else (false, [s]) :: splitAtomicRuns rest

mutual
def St.cAtom (p : Place) (names : Said) (d : String) (scalars : List (String × Nat)) (optMode : Bool) (env : AbsEnv) : St → String
  | .act o a i e =>
      let r := p.decl.reg a
      let at_ := placeAt p names scalars optMode a i
      if !optMode then
        s!"{d}{r.change o at_ (e.c p names scalars false) false}\n"
      else
        let used := names.map (·.1) ++ names.map (·.2) ++ e.names ++ namess i ++ [a]
        let (binds, finalEx) := cseHoist e used
        if binds.isEmpty then
          s!"{d}{r.change o at_ (e.c p names scalars true) true}\n"
        else
          let (decls, _) := cseEmitBinds p names scalars env binds [finalEx] s!"{d}    " "\n"
          s!"{d}\{\n{decls}{d}    {r.change o at_ (finalEx.c p names scalars true) true}\n{d}}\n"
  | .swap a i b j =>
      let r := p.decl.reg a
      s!"{d}GLEAN_SWAP({r.type}, {placeAt p names scalars optMode a i}, {placeAt p names scalars optMode b j});\n"
  | .trade a i m b j o =>
      let r := p.decl.reg a; let q := p.decl.reg b
      let line := tradeC r q (placeAt p names scalars optMode a i) (placeAt p names scalars optMode b j)
        (m.c p names scalars optMode) (o.c p names scalars optMode) m o optMode
      s!"{d}{line}\n"
  | _ => ""
end

partial def St.c (p : Place) (names : Said) (d : String) (k : Nat) (scalars : List (String × Nat) := []) (optMode : Bool := false) (env : AbsEnv := []) : St → String
  | .skip => ""
  | .act o a i e => St.cAtom p names d scalars optMode env (.act o a i e)
  | .swap a i b j => St.cAtom p names d scalars optMode env (.swap a i b j)
  | .trade a i m b j o => St.cAtom p names d scalars optMode env (.trade a i m b j o)
  | .seq s t =>
      if !optMode then
        s.c p names d k scalars false env ++ t.c p names d k scalars false env
      else
        let flat := (St.seq s t).flat
        let runs := splitAtomicRuns flat
        let emitRun (idx : Nat) (isAtom : Bool) (sts : List St) : String :=
          if isAtom && sts.length >= 2 then
            let used := names.map (·.1) ++ names.map (·.2)
            let (binds, sts') := cseHoistBlock sts used (k * 8 + idx)
            if binds.isEmpty then
              String.join (sts.map fun st => st.c p names d (k + idx) scalars true env)
            else
              let tailExs := (sts'.map stAtomicExs).flatten
              let (decls, env') := cseEmitBinds p names scalars env binds tailExs s!"{d}    " "\n"
              let body := String.join (sts'.map fun st => St.cAtom p names (d ++ "    ") scalars true env' st)
              s!"{d}\{\n{decls}{body}{d}}\n"
          else
            String.join (sts.map fun st => st.c p names d (k + idx) scalars true env)
        String.join (((List.range runs.length).zip runs).map fun (idx, (isAtom, sts)) => emitRun idx isAtom sts)
  | .when c s => s!"{d}if ({bare (c.c p names scalars optMode)}) \{\n{s.c p names (d ++ "    ") k scalars optMode env}{d}}\n"
  | .let x e s =>
      let cx := if x == "sh" && !p.shared.isEmpty then s!"glean_let_sh_{k}" else cname x
      let names' := if cx == x then names else (x, cx) :: names
      let av := e.absVal p.decl env
      let env' := (x, av) :: env
      let narrowI32 := optMode && av.fitsI32 && s.noWideI32Risk x p.decl env'
      let declLine :=
        if narrowI32 then s!"{d}    const int32_t {cx} = (int32_t)({e.c p names scalars optMode});\n"
        else s!"{d}    const __auto_type {cx} = {e.c p names scalars optMode};\n"
      s!"{d}\{\n{declLine}{s.c p names' (d ++ "    ") (k + 1) scalars optMode env'}{d}}\n"
  | .each u x e s =>
      let cx := cname x
      let envLoop := (x, AbsVal.loopIdx (e.absVal p.decl env)) :: env
      let emitLoop : String :=
        let indep := !p.nested && s.indep p.decl x
        let simdOk := indep && !s.hasBranch
        if simdOk then
          -- By `glean.rounds_rev_eq_fwd`, cross-iteration independent loops commute identically in forward order,
          -- unlocking canonical `#pragma omp simd` and forward hardware prefetching on both `fwd` and `back`.
          s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({e.c p names scalars optMode});\n{d}    #ifdef _OPENMP\n{d}    #ifndef __CUDA_ARCH__\n{d}    #pragma omp simd\n{d}    #endif\n{d}    #endif\n{d}    for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n{s.c p names (d ++ "        ") (k + 1) scalars optMode envLoop}{d}    }\n{d}}\n"
        else if u then
          s!"{d}for (int32_t {cx} = 0, end{k} = (int32_t)({e.c p names scalars optMode}); {cx} < end{k}; {cx}++) \{\n{s.c p names (d ++ "    ") (k + 1) scalars optMode envLoop}{d}}\n"
        else
          s!"{d}for (int32_t {cx} = (int32_t)({e.c p names scalars optMode}); {cx}-- > 0;) \{\n{s.c p names (d ++ "    ") (k + 1) scalars optMode envLoop}{d}}\n"
      -- Unroll small constant inner leaf loops (`1 <= n <= 8`, proved exact by `rounds_unroll_*`).
      match e with
      | .num n =>
          if n ≥ 1 && n ≤ 8 && !s.hasEach then
            let idxs := if u then List.range n.toNat else (List.range n.toNat).reverse
            String.join (idxs.map fun j => s.c p ((x, toString j) :: names) d (k + 1) scalars optMode ((x, AbsVal.const (Int.ofNat j)) :: env))
          else emitLoop
      | _ => emitLoop
  | .once out a i c s =>
      let r := p.decl.reg a; let at_ := placeAt p names scalars optMode a i; let z := p.decl.before a
      let now := match r.clock with | some (_, e) => e.c p (r.index.zip (cs p names scalars optMode i) ++ names) scalars optMode | none => "0"
      if out then s!"{d}\{\n{d}    const int64_t now{k} = {now};\n{d}    glean_true(now{k} != {z} && ({r.type})now{k} == now{k} && {at_} != now{k});\n{d}    if ({at_} == {z} && {c.c p names scalars optMode}) \{\n{d}        {at_} = ({r.type})now{k};\n{s.c p names (d ++ "        ") (k + 1) scalars optMode env}{d}    }\n{d}}\n"
      else s!"{d}if ({at_} == ({r.type})({now})) \{\n{s.c p names (d ++ "    ") (k + 1) scalars optMode env}{d}    {at_} = {z};\n{d}    glean_true({c.c p names scalars optMode});\n{d}} else glean_true(!({at_} == {z} && {c.c p names scalars optMode}));\n"
  | .given f l _ ts s =>
      let call := (p.look f).c (cs p names scalars optMode l)
      let sum := " + ".intercalate (ts.filterMap fun t => (p.tables.find? (·.name == t)).bind fun t => if t.all == "" then none else some s!"glean_sum(&{t.all}, sizeof({t.all}))")
      let body := s.c p names (d ++ "    ") (k + 1) scalars optMode env
      if sum == "" then s!"{d}\{\n{d}    {call}\n{body}{d}}\n"
      else s!"{d}\{\n{d}    {call}\n#ifdef GLEAN_TRUE\n{d}    const uint64_t saw{k} = {sum};\n#endif\n{body}#ifdef GLEAN_TRUE\n{d}    {call}\n{d}    glean_true(saw{k} == {sum});\n#endif\n{d}}\n"
  | .lend a n s => let r := p.decl.reg a
      -- a strung borrowing gives back what it was lent as nothing by its form (`strung_nothing`), and its run is asked nothing
      if n >= 1 && n <= 8 && s.constWire a n then
        let decls := String.join ((List.range n).map fun j => s!"{d}    {r.type} {a}_{j} = 0;\n")
        let asks := if s.strung p.decl a then "" else String.join ((List.range n).map fun j => s!"{d}    glean_true({a}_{j} == 0);\n")
        s!"{d}\{\n{decls}{s.c p names (d ++ "    ") k ((a, n) :: scalars) optMode env}{asks}{d}}\n"
      else
        let asks := if s.strung p.decl a then "" else String.join ((List.range n).map fun j => s!"{d}    glean_true({a}[{j}] == 0);\n")
        s!"{d}\{\n{d}    {r.type} {a}[{n}] = \{ 0 };\n{s.c p names (d ++ "    ") k scalars optMode env}{asks}{d}}\n"

/-- unwrap outer LICM-hoisted `.let` bindings around a CUDA-eligible statement. -/
private def unwrapCudaLets : St → List (String × Ex) × St
  | .let x e s => let (bs, inner) := unwrapCudaLets s; ((x, e) :: bs, inner)
  | s => ([], s)

/-- extract a single CUDA `indep` stage `(lets, loopVar, bound, body)` if eligible. -/
private def cudaStageOf (p : Place) (st : St) : Option (List (String × Ex) × String × Ex × St) :=
  let (bs, inner) := unwrapCudaLets st
  match inner with
  | .each _ x bound body =>
      if body.indep p.decl x then some (bs, x, bound, body) else none
  | _ => none

/-- group consecutive CUDA stages with matching compile-time small bound `1 <= N <= 256`
    into a single fused CTA kernel separated by `GLEAN_STAGE_BARRIER()` (`__syncthreads()`). -/
private def groupCudaStages (stages : List (List (String × Ex) × String × Ex × St)) :
    List (Option Int × List (List (String × Ex) × String × Ex × St)) :=
  let smallN (b : Ex) : Option Int :=
    match b with | .num n => if 1 ≤ n && n ≤ 256 then some n else none | _ => none
  let rec go : List (List (String × Ex) × String × Ex × St) → List (Option Int × List (List (String × Ex) × String × Ex × St))
    | [] => []
    | st :: rest =>
        match smallN st.2.2.1, go rest with
        | some n, (some m, grp) :: tail =>
            if n == m then (some n, st :: grp) :: tail
            else (some n, [st]) :: (some m, grp) :: tail
        | sn, other => (sn, [st]) :: other
  go stages

/-- emit CUDA let prelude bindings inside a kernel stage, tracking `AbsEnv`. -/
private def emitCudaLets (p : Place) (bs : List (String × Ex)) (d : String) (optMode : Bool) (env : AbsEnv) :
    String × Said × AbsEnv :=
  let rec go (l : List (String × Ex)) (idx : Nat) (names : Said) (curEnv : AbsEnv) (acc : String) :
      String × Said × AbsEnv :=
    match l with
    | [] => (acc, names, curEnv)
    | (x, e) :: rest =>
        let cx := if x == "sh" && !p.shared.isEmpty then s!"glean_let_sh_{idx}" else cname x
        let names' := if cx == x then names else (x, cx) :: names
        let av := e.absVal p.decl curEnv
        let nextEnv := (x, av) :: curEnv
        let decl := if optMode && av.fitsI32 then
          s!"{d}const int32_t {cx} = (int32_t)({e.c p names [] optMode});\n"
        else
          s!"{d}const __auto_type {cx} = {e.c p names [] optMode};\n"
        go rest (idx + 1) names' nextEnv (acc ++ decl)
  go bs 0 [] env ""

/-- emit a single CUDA stage body with warp-convergent hardware `when` vacuum skip (`__any_sync`)
    when the loop body is a top-level `.when c inner`. -/
private def emitCudaStageBody (p : Place) (bs : List (String × Ex)) (x : String) (tidExpr boundC : String)
    (body : St) (d : String) (optMode : Bool) : String :=
  let cx := cname x
  let (letDecls, letNames, letEnv) := emitCudaLets p bs d optMode []
  let loopEnv := (x, AbsVal.loopIdx (Ex.num 256 |>.absVal p.decl letEnv)) :: letEnv
  match body.flat with
  | [.when cond inner] =>
      let condC := bare (cond.c p letNames [] optMode)
      let innerC := inner.c p letNames (d ++ "            ") 0 [] optMode loopEnv
      s!"{d}\{\n{letDecls}{d}    const int32_t {cx} = {tidExpr};\n{d}    const int glean_c_ = ({cx} < (int32_t)({boundC})) && (int)({condC});\n{d}    if (__any_sync(0xffffffffu, glean_c_)) \{\n{d}        if (glean_c_) \{\n{innerC}{d}        }\n{d}    }\n{d}}\n"
  | _ =>
      let bodyC := body.c p letNames (d ++ "        ") 0 [] optMode loopEnv
      s!"{d}\{\n{letDecls}{d}    const int32_t {cx} = {tidExpr};\n{d}    if ({cx} < (int32_t)({boundC})) \{\n{bodyC}{d}    }\n{d}}\n"

/-- emit portable sm_75/sm_86 CUDA kernels & launchers for `St.indep`-certified laws,
    automatically fusing `>= 2` consecutive small-bound (`1 <= N <= 256`) stages into ONE single-CTA
    kernel with `GLEAN_STAGE_BARRIER()` (`__syncthreads()`) and warp-uniform `when` vacuum skip (`__any_sync`). -/
def St.cudaKernels (p : Place) (name args : String) (s : St) (back : Bool) (optMode : Bool := false) (cudaOcc : Bool := false) : Option String :=
  if p.nested then none else
  let (outerLets, core) := unwrapCudaLets s
  let flat := core.flat
  let stagesOpt := flat.map (cudaStageOf p)
  if flat.isEmpty || stagesOpt.any Option.isNone then none
  else
    let stages := stagesOpt.filterMap id
    let groups := groupCudaStages stages
    let suf := if back then "_back" else ""
    let lb := if cudaOcc then " GLEAN_CUDA_LAUNCH_BOUNDS" else ""
    let shUnused := if !p.shared.isEmpty && ((args.splitOn "*sh").length > 1 || (args.splitOn " sh").length > 1) then "    (void)sh;\n" else ""
    let (outerDecls, _, _) := emitCudaLets p outerLets "    " optMode []
    let indexed := (List.range groups.length).zip groups
    let kernels := String.join (indexed.map fun (gidx, (fusedN, grp)) =>
      match fusedN, grp with
      | some n, _ :: _ :: _ =>
          -- Multi-stage fused single-CTA kernel (`1 <= N <= 256`): 1 launch, stages separated by `__syncthreads()`.
          let stageBlocks := grp.map fun (bs, x, _, body) =>
            emitCudaStageBody p bs x "(int32_t)threadIdx.x" (toString n) body "    " optMode
          let joined := "    GLEAN_STAGE_BARRIER();\n".intercalate stageBlocks
          s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{outerDecls}{joined}}\n"
      | _, [(bs, x, bound, body)] =>
          let bC := bound.c p [] [] optMode
          let stageCode := emitCudaStageBody p bs x "(glean_base_ + (int32_t)threadIdx.x)" "glean_n_" body "        " optMode
          s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{outerDecls}    const int32_t glean_n_ = (int32_t)({bC});\n    for (int32_t glean_base_ = (int32_t)(blockIdx.x * blockDim.x); glean_base_ < glean_n_; glean_base_ += (int32_t)(gridDim.x * blockDim.x)) \{\n{stageCode}    }\n}\n"
      | _, _ => "")
    let argNames :=
      let parts := args.splitOn ","
      ", ".intercalate (parts.filterMap fun part =>
        let toks := (part.replace "*" " ").splitOn " " |>.filter (!·.isEmpty)
        toks.getLast?)
    let launches := String.join (indexed.map fun (gidx, (fusedN, grp)) =>
      match fusedN, grp with
      | some _, _ :: _ :: _ =>
          s!"    glean_k_{name}{suf}_{gidx}<<<1, 256, 0, glean_stream_>>>({argNames});\n"
      | _, [(_, _, bound, _)] =>
          let bC := bound.c p [] [] optMode
          s!"    \{\n        const int32_t n_ = (int32_t)({bC});\n        if (n_ > 0) \{ const int32_t g_ = (n_ + 255) / 256; glean_k_{name}{suf}_{gidx}<<<g_ < 65535 ? g_ : 65535, 256, 0, glean_stream_>>>({argNames}); }\n    }\n"
      | _, _ => "")
    some s!"#ifdef __CUDACC__\n{kernels}static inline __attribute__((unused)) void {name}{suf}_cuda_stream({args}, cudaStream_t glean_stream_) \{\n{launches}}\nstatic inline __attribute__((unused)) void {name}{suf}_cuda({args}) \{\n    {name}{suf}_cuda_stream({argNames}, (cudaStream_t)0);\n}\n#endif\n"

/-- emit O(1) auto-rotor jump functions for pure additive rotor laws (`St.isRotorStep`). -/
def St.rotorJumpC (p : Place) (stepsVar : String) (optMode : Bool := false) : St → Option String
  | .skip => some ""
  | .act o a i e =>
      match o with
      | .add | .sub =>
          let r := p.decl.reg a
          let at_ := placeAt p [] [] optMode a i
          let eS := e.c p [] [] optMode
          let u := if r.type == "int64_t" || r.type == "uint64_t" then "uint64_t" else "uint32_t"
          let opS := if o == .add then "+" else "-"
          if whole r then some s!"        {at_} = ({r.type})(({u}){at_} {opS} ({u})({eS}) * ({u}){stepsVar});\n"
          else none
      | _ => none
  | .each _ x bound body =>
      let cx := cname x
      match body.rotorJumpC p stepsVar optMode with
      | some inner =>
          some s!"    for (int32_t {cx} = 0, end0 = (int32_t)({bound.c p [] [] optMode}); {cx} < end0; {cx}++) \{\n{inner}    }\n"
      | none => none
  | .seq s t =>
      match s.rotorJumpC p stepsVar optMode, t.rotorJumpC p stepsVar optMode with
      | some a, some b => some (a ++ b)
      | _, _ => none
  | _ => none

/-- emit O(log T) `SL(2, Z)` `Mat2.pow` jump body for coupled 2-register unimodular linear recurrences
    (backed by `sl2_det_mul`, `sl2_inv_left`, `sl2_pow_det`, `sl2_apply_pow`). -/
def St.sl2JumpC (p : Place) (stepsVar : String) (optMode : Bool := false) (s : St) : Option String :=
  match s.flat with
  | [.each _ x bound body] =>
      match body.sl2Step p.decl with
      | some (a, i, b, j, m) =>
          let ra := p.decl.reg a
          let u := if ra.type == "int64_t" || ra.type == "uint64_t" then "uint64_t" else "uint32_t"
          let cx := cname x
          let aAt := placeAt p [] [] optMode a i
          let bAt := placeAt p [] [] optMode b j
          let bC := bound.c p [] [] optMode
          some (
            s!"    uint64_t g_n_ = ({stepsVar} > 0) ? (uint64_t){stepsVar} : 0u;\n" ++
            s!"    {u} r00 = 1u, r01 = 0u, r10 = 0u, r11 = 1u;\n" ++
            s!"    {u} m00 = ({u})(int64_t)({m.a}), m01 = ({u})(int64_t)({m.b}), m10 = ({u})(int64_t)({m.c}), m11 = ({u})(int64_t)({m.d});\n" ++
            s!"    while (g_n_ > 0u) \{\n" ++
            s!"        if (g_n_ & 1u) \{\n" ++
            s!"            const {u} t00 = ({u})(r00 * m00 + r01 * m10), t01 = ({u})(r00 * m01 + r01 * m11);\n" ++
            s!"            const {u} t10 = ({u})(r10 * m00 + r11 * m10), t11 = ({u})(r10 * m01 + r11 * m11);\n" ++
            s!"            r00 = t00; r01 = t01; r10 = t10; r11 = t11;\n" ++
            s!"        }\n" ++
            s!"        const {u} n00 = ({u})(m00 * m00 + m01 * m10), n01 = ({u})(m00 * m01 + m01 * m11);\n" ++
            s!"        const {u} n10 = ({u})(m10 * m00 + m11 * m10), n11 = ({u})(m10 * m01 + m11 * m11);\n" ++
            s!"        m00 = n00; m01 = n01; m10 = n10; m11 = n11;\n" ++
            s!"        g_n_ >>= 1;\n" ++
            s!"    }\n" ++
            s!"    for (int32_t {cx} = 0, end0 = (int32_t)({bC}); {cx} < end0; {cx}++) \{\n" ++
            s!"        const {u} va_ = ({u}){aAt}, vb_ = ({u}){bAt};\n" ++
            s!"        {aAt} = ({ra.type})(r00 * va_ + r01 * vb_);\n" ++
            s!"        {bAt} = ({ra.type})(r10 * va_ + r11 * vb_);\n" ++
            s!"    }\n")
      | none => none
  | _ =>
      match s.sl2Step p.decl with
      | some (a, i, b, j, m) =>
          let ra := p.decl.reg a
          let u := if ra.type == "int64_t" || ra.type == "uint64_t" then "uint64_t" else "uint32_t"
          let aAt := placeAt p [] [] optMode a i
          let bAt := placeAt p [] [] optMode b j
          some (
            s!"    uint64_t g_n_ = ({stepsVar} > 0) ? (uint64_t){stepsVar} : 0u;\n" ++
            s!"    {u} r00 = 1u, r01 = 0u, r10 = 0u, r11 = 1u;\n" ++
            s!"    {u} m00 = ({u})(int64_t)({m.a}), m01 = ({u})(int64_t)({m.b}), m10 = ({u})(int64_t)({m.c}), m11 = ({u})(int64_t)({m.d});\n" ++
            s!"    while (g_n_ > 0u) \{\n" ++
            s!"        if (g_n_ & 1u) \{\n" ++
            s!"            const {u} t00 = ({u})(r00 * m00 + r01 * m10), t01 = ({u})(r00 * m01 + r01 * m11);\n" ++
            s!"            const {u} t10 = ({u})(r10 * m00 + r11 * m10), t11 = ({u})(r10 * m01 + r11 * m11);\n" ++
            s!"            r00 = t00; r01 = t01; r10 = t10; r11 = t11;\n" ++
            s!"        }\n" ++
            s!"        const {u} n00 = ({u})(m00 * m00 + m01 * m10), n01 = ({u})(m00 * m01 + m01 * m11);\n" ++
            s!"        const {u} n10 = ({u})(m10 * m00 + m11 * m10), n11 = ({u})(m10 * m01 + m11 * m11);\n" ++
            s!"        m00 = n00; m01 = n01; m10 = n10; m11 = n11;\n" ++
            s!"        g_n_ >>= 1;\n" ++
            s!"    }\n" ++
            s!"    const {u} va_ = ({u}){aAt}, vb_ = ({u}){bAt};\n" ++
            s!"    {aAt} = ({ra.type})(r00 * va_ + r01 * vb_);\n" ++
            s!"    {bAt} = ({ra.type})(r10 * va_ + r11 * vb_);\n")
      | none => none

/-- a step, out and back (plus optional portable CUDA & auto-rotor / O(log T) SL(2,Z) jump helpers) -/
def St.print (s : St) (p : Place) (name args : String) (emitCuda : Bool := false) (optMode : Bool := false) (cudaOcc : Bool := false) : String :=
  let s' := if optMode then s.optimize p.decl else s
  let qual := if emitCuda then "static inline __attribute__((unused)) GLEAN_HD void" else "static void"
  let shUnused := if !p.shared.isEmpty && ((args.splitOn "*sh").length > 1 || (args.splitOn " sh").length > 1) then "    (void)sh;\n" else ""
  let base := s!"{qual} {name}({args}) \{\n{shUnused}{s'.c p [] "    " 0 [] optMode []}}\n{qual} {name}_back({args}) \{\n{shUnused}{s'.back.c p [] "    " 0 [] optMode []}}\n"
  let cuda := if !emitCuda then "" else
    (s'.cudaKernels p name args false optMode cudaOcc).getD "" ++ (s'.back.cudaKernels p name args true optMode cudaOcc).getD ""
  let rotor :=
    if !p.nested && s'.isRotorStep p.decl then
      match s'.rotorJumpC p "glean_steps_" optMode, s'.back.rotorJumpC p "glean_steps_" optMode with
      | some fwd, some bwd =>
          if fwd == "" then "" else
            s!"static inline __attribute__((unused)) void {name}_jump({args}, int64_t glean_steps_) \{\n{fwd}}\nstatic inline __attribute__((unused)) void {name}_jump_back({args}, int64_t glean_steps_) \{\n{bwd}}\n"
      | _, _ => ""
    else if !p.nested then
      match s'.sl2JumpC p "glean_steps_" optMode, s'.back.sl2JumpC p "glean_steps_" optMode with
      | some fwd, some bwd =>
          s!"static inline __attribute__((unused)) void {name}_jump({args}, int64_t glean_steps_) \{\n{fwd}}\nstatic inline __attribute__((unused)) void {name}_jump_back({args}, int64_t glean_steps_) \{\n{bwd}}\n"
      | _, _ => ""
    else ""
  base ++ cuda ++ rotor

def Fn.c (p : Place) (f : Fn) (optMode : Bool := false) : String :=
  let body := if optMode then f.body.opt else f.body
  let sig := s!"static inline __attribute__((unused)) GLEAN_HD int64_t {f.name}({if f.args.isEmpty then "void" else ", ".intercalate (f.args.map fun a => s!"int64_t {cname a}")})"
  if !optMode then
    s!"{sig} \{ return {bare (body.c p [] [] false)}; }\n"
  else
    let (binds, finalEx) := cseHoist body f.args
    if binds.isEmpty then
      s!"{sig} \{ return {bare (finalEx.c p [] [] true)}; }\n"
    else
      let (lets, _) := cseEmitBinds p [] [] [] binds [finalEx] "" " "
      s!"{sig} \{ {lets}return {bare (finalEx.c p [] [] true)}; }\n"
/-- the bytes of a world, as c counts them -/
def Place.bytes (p : Place) : String := " + ".intercalate ((p.regs.filter (·.2 ≠ [])).map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))
/-- the memory of a world that glean lays out itself: every byte of it belongs to a register -/
def Place.print (p : Place) (optMode : Bool := false) : String :=
  let own := p.regs.filter (·.2 ≠ [])
  let shOwn := p.shared.filter (·.2 ≠ [])
  let layoutDims (n : List String) : List String := if p.soa && n.length == 2 then n.reverse else n
  let shDecl := if shOwn.isEmpty then "" else
    s!"typedef struct {p.name}_shared \{\n" ++ String.join (shOwn.map fun (r, n) => s!"    {r.type} {r.name}{String.join ((layoutDims n).map fun k => s!"[{k}]")};\n") ++ s!"} {p.name}_shared;\n_Static_assert(sizeof({p.name}_shared) == {" + ".intercalate (shOwn.map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))}, \"every byte is a shared register's\");\n"
  let ownDecl := if own.isEmpty then "" else
    s!"typedef struct {p.name} \{\n" ++ String.join (own.map fun (r, n) => s!"    {r.type} {r.name}{String.join ((layoutDims n).map fun k => s!"[{k}]")};\n") ++ s!"} {p.name};\n_Static_assert(sizeof({p.name}) == {" + ".intercalate (own.map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))}, \"every byte is a register's\");\n"
  String.join (p.fns.map (Fn.c p · optMode)) ++ shDecl ++ ownDecl

def headBase : String := "#ifndef GLEAN_SAID_BASE
#define GLEAN_SAID_BASE
#ifndef GLEAN_SAID
#define GLEAN_SAID
#endif
#include <stddef.h>
#include <stdint.h>
#if defined(__GNUC__) || defined(__clang__) || defined(__CUDACC__)
#define GLEAN_RESTRICT __restrict__
#else
#define GLEAN_RESTRICT
#endif
#ifdef __CUDACC__
#define GLEAN_HD __host__ __device__
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 6)
#else
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 4)
#endif
#define GLEAN_STAGE_BARRIER() __syncthreads()
#else
#define GLEAN_HD
#define GLEAN_CUDA_LAUNCH_BOUNDS
#define GLEAN_STAGE_BARRIER() ((void)0)
#endif
#ifdef __cplusplus
#ifndef __auto_type
#define __auto_type auto
#endif
#endif
/* with GLEAN_TRUE every number the theorem asks for is looked at, and at the end it says how many were not so */
#ifdef GLEAN_TRUE
#include <stdio.h>
#include <string.h>
#ifdef __CUDACC__
__managed__ static unsigned long long glean_asked, glean_wrong;
#ifdef __CUDA_ARCH__
#define glean_true(c) ((void)(atomicAdd(&glean_asked, 1ULL), atomicAdd(&glean_wrong, (unsigned long long)(!(c)))))
#else
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
#else
static int64_t glean_asked, glean_wrong;
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
static __attribute__((destructor)) void glean_says(void) { fprintf(stderr, \"%lld numbers were asked for and %lld of them were wrong\\n\", (long long)glean_asked, (long long)glean_wrong); }
static inline __attribute__((unused)) uint64_t glean_sum(const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p;
    uint64_t h0 = UINT64_C(1469598103934665603), h1 = UINT64_C(1469598103934665603) ^ UINT64_C(0x9e3779b97f4a7c15);
    uint64_t h2 = UINT64_C(1469598103934665603) ^ UINT64_C(0xbf58476d1ce4e5b9), h3 = UINT64_C(1469598103934665603) ^ UINT64_C(0x94d049bb133111eb);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, b + i, 8); memcpy(&w1, b + i + 8, 8); memcpy(&w2, b + i + 16, 8); memcpy(&w3, b + i + 24, 8);
        h0 = (h0 ^ w0) * UINT64_C(1099511628211); h1 = (h1 ^ w1) * UINT64_C(1099511628211);
        h2 = (h2 ^ w2) * UINT64_C(1099511628211); h3 = (h3 ^ w3) * UINT64_C(1099511628211);
    }
    uint64_t h = (h0 ^ (h1 * UINT64_C(0x9e3779b97f4a7c15))) ^ (h2 * UINT64_C(0xbf58476d1ce4e5b9)) ^ (h3 * UINT64_C(0x94d049bb133111eb));
    for (; i < n; i++) h = (h ^ b[i]) * UINT64_C(1099511628211);
    return h;
}
#else
#define glean_true(c) ((void)0)
#endif
/* v + e in the m numbers from lo on, for a v that is one of them */
static inline __attribute__((unused)) GLEAN_HD int32_t glean_round(int32_t v, int64_t e, int32_t lo, int32_t m) {
    int64_t s = (int64_t)v + (e % (int64_t)m);
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_rest(int64_t a, int64_t m) { const int64_t r = a % m; return r < 0 ? r + m : r; }
#define GLEAN_SWAP(T, a, b) do { const T s_ = (a); (a) = (b); (b) = s_; } while (0)
#endif
"

def headFixedQ : String := "#ifndef GLEAN_SAID_FIXEDQ
#define GLEAN_SAID_FIXEDQ
/* numbers with thirty-two bits after the point: pure integer, 0-libm, freestanding across CPU, 0-import wasm32 and CUDA */
#if defined(__wasm32__) || !defined(__SIZEOF_INT128__)
typedef struct { uint64_t hi, lo; } glean_u128;
static inline __attribute__((unused)) glean_u128 glean_umul128(uint64_t a, uint64_t b) {
    const uint64_t a0 = (uint32_t)a, a1 = a >> 32, b0 = (uint32_t)b, b1 = b >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    glean_u128 r; r.lo = (mid << 32) | (uint32_t)p00; r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32); return r;
}
static inline __attribute__((unused)) glean_u128 glean_uadd128(glean_u128 a, glean_u128 b) {
    glean_u128 r; r.lo = a.lo + b.lo; r.hi = a.hi + b.hi + (r.lo < a.lo); return r;
}
static inline __attribute__((unused)) int glean_ugt128(glean_u128 a, glean_u128 b) { return a.hi != b.hi ? a.hi > b.hi : a.lo > b.lo; }
static inline __attribute__((unused)) int glean_ule128(glean_u128 a, glean_u128 b) { return !glean_ugt128(a, b); }
static inline __attribute__((unused)) uint64_t glean_div128(uint64_t hi, uint64_t lo, uint64_t d) {
    if (d == 0u) return 0u;
    if (hi == 0u) return lo / d;
    const int s = __builtin_clzll(d);
    const uint64_t vn = d << s;
    const uint64_t vn1 = vn >> 32, vn0 = (uint32_t)vn;
    const uint64_t un32 = s ? ((hi << s) | (lo >> (64 - s))) : hi;
    const uint64_t un10 = lo << s;
    const uint64_t un1 = un10 >> 32, un0 = (uint32_t)un10;
    uint64_t q1 = un32 / vn1;
    uint64_t rhat = un32 - q1 * vn1;
    while (q1 >= (UINT64_C(1) << 32) || q1 * vn0 > (rhat << 32) + un1) {
        q1--; rhat += vn1;
        if (rhat >= (UINT64_C(1) << 32)) break;
    }
    const uint64_t un21 = (un32 << 32) + un1 - q1 * vn;
    uint64_t q0 = un21 / vn1;
    rhat = un21 - q0 * vn1;
    while (q0 >= (UINT64_C(1) << 32) || q0 * vn0 > (rhat << 32) + un0) {
        q0--; rhat += vn1;
        if (rhat >= (UINT64_C(1) << 32)) break;
    }
    return (q1 << 32) | q0;
}
static inline __attribute__((unused)) int64_t glean_mulq(int64_t a, int64_t b) {
    const uint64_t ua = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, ub = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    const glean_u128 p = glean_umul128(ua, ub);
    if ((a < 0) != (b < 0)) {
        const uint64_t lo = ~p.lo + 1u, hi = ~p.hi + (lo == 0);
        return (int64_t)((hi << 32) | (lo >> 32));
    }
    return (int64_t)((p.hi << 32) | (p.lo >> 32));
}
static inline __attribute__((unused)) uint64_t glean_root128_parts(uint64_t hi, uint64_t lo) {
    if (hi == 0 && lo == 0) return 0;
    const glean_u128 n = { hi, lo };
    const int bits = hi ? (128 - __builtin_clzll(hi)) : (64 - __builtin_clzll(lo));
    const int half = (bits + 1) >> 1;
    uint64_t r = (half >= 64) ? UINT64_MAX : (UINT64_C(1) << half);
    for (int it = 0; it < 7; it++) {
        const uint64_t q = (hi >= r) ? UINT64_MAX : glean_div128(hi, lo, r);
        const uint64_t next = (r >> 1) + (q >> 1) + (r & q & 1u);
        if (next >= r) break;
        r = next;
    }
    while (glean_ugt128(glean_umul128(r, r), n)) r--;
    while (r < UINT64_MAX && glean_ule128(glean_umul128(r + 1u, r + 1u), n)) r++;
    return r;
}
static inline __attribute__((unused)) int64_t glean_sqrtq(int64_t a) { return a <= 0 ? 0 : (int64_t)glean_root128_parts((uint64_t)a >> 32, (uint64_t)a << 32); }
static inline __attribute__((unused)) int64_t glean_hypq(int64_t a, int64_t b) {
    const uint64_t x = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, y = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    if ((x | y) >> 62) { const glean_u128 s = glean_uadd128(glean_umul128(x >> 1, x >> 1), glean_umul128(y >> 1, y >> 1)); return (int64_t)glean_root128_parts(s.hi, s.lo) * 2; }
    const glean_u128 s = glean_uadd128(glean_umul128(x, x), glean_umul128(y, y));
    return (int64_t)glean_root128_parts(s.hi, s.lo);
}
static inline __attribute__((unused)) int64_t glean_rootq(int64_t a, int64_t b) {
    if (a == 0 || b == 0 || (a < 0) != (b < 0)) return 0;
    const glean_u128 p = glean_umul128(a < 0 ? 0 - (uint64_t)a : (uint64_t)a, b < 0 ? 0 - (uint64_t)b : (uint64_t)b);
    return (int64_t)glean_root128_parts(p.hi, p.lo);
}
#else
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mulq(int64_t a, int64_t b) { return (int64_t)(((__int128)a * b) >> 32); }
static inline __attribute__((unused)) GLEAN_HD uint64_t glean_div128(uint64_t hi, uint64_t lo, uint64_t d) {
#if defined(__x86_64__) && !defined(__CUDA_ARCH__)
    uint64_t q, r; __asm__(\"divq %4\" : \"=a\"(q), \"=d\"(r) : \"a\"(lo), \"d\"(hi), \"r\"(d) : \"cc\"); (void)r; return q;
#else
    return (uint64_t)((((unsigned __int128)hi << 64) | lo) / d);
#endif
}
/* exact floor(sqrt(n)) for all n < 2^126 using pure-integer clz + Heron iteration (0 libm, 0 FP) */
static inline __attribute__((unused)) GLEAN_HD uint64_t glean_root128(unsigned __int128 n) {
    if (n == 0) return 0;
    const uint64_t hi = (uint64_t)(n >> 64);
    const int bits = hi ? (128 - __builtin_clzll(hi)) : (64 - __builtin_clzll((uint64_t)n));
    const int half = (bits + 1) >> 1;
    uint64_t r = (half >= 64) ? UINT64_MAX : (UINT64_C(1) << half);
    for (int it = 0; it < 7; it++) {
        const uint64_t q = (hi >= r) ? UINT64_MAX : glean_div128(hi, (uint64_t)n, r);
        const uint64_t next = (uint64_t)(((unsigned __int128)r + q) >> 1);
        if (next >= r) break;
        r = next;
    }
    while ((unsigned __int128)r * r > n) r--;
    while ((unsigned __int128)(r + 1) * (r + 1) <= n) r++;
    return r;
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_sqrtq(int64_t a) { return a <= 0 ? 0 : (int64_t)glean_root128((unsigned __int128)(uint64_t)a << 32); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_hypq(int64_t a, int64_t b) {
    const uint64_t x = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, y = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    if ((x | y) >> 62) return (int64_t)glean_root128((unsigned __int128)(x >> 1) * (x >> 1) + (unsigned __int128)(y >> 1) * (y >> 1)) * 2;
    return (int64_t)glean_root128((unsigned __int128)x * x + (unsigned __int128)y * y);
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_rootq(int64_t a, int64_t b) {
    if (a == 0 || b == 0 || (a < 0) != (b < 0)) return 0;
    return (int64_t)glean_root128((unsigned __int128)(a < 0 ? 0 - (uint64_t)a : (uint64_t)a) * (b < 0 ? 0 - (uint64_t)b : (uint64_t)b));
}
#endif
/* fast branchless zero-LUT Q32.32 log2 via t=(x-1)/(x+1) in pure 64-bit integer arithmetic (0 LUT, 0 FP, 0 FMA, 0 libm, bit-exact across CPU/wasm32/CUDA) */
static inline __attribute__((unused)) GLEAN_HD int64_t glean_log2q(int64_t a) {
    if (a <= 0) return -(INT64_C(64) << 32);
#ifdef __CUDA_ARCH__
    const int e = 63 - __clzll((long long)a);
#else
    const int e = 63 - __builtin_clzll((uint64_t)a);
#endif
    const int64_t r = (int64_t)(e - 32) * (INT64_C(1) << 32);
    const uint64_t m = e >= 32 ? (uint64_t)a >> (e - 32) : (uint64_t)a << (32 - e);
    const uint64_t t = ((m - (UINT64_C(1) << 32)) << 32) / (m + (UINT64_C(1) << 32));
    const uint64_t t2 = (t * t) >> 32;
    uint64_t p = UINT64_C(238320308);
    p = UINT64_C(281651274) + ((p * t2) >> 32);
    p = UINT64_C(344240445) + ((p * t2) >> 32);
    p = UINT64_C(442594858) + ((p * t2) >> 32);
    p = UINT64_C(619632802) + ((p * t2) >> 32);
    p = UINT64_C(1032721336) + ((p * t2) >> 32);
    p = UINT64_C(3098164009) + ((p * t2) >> 32);
    uint64_t frac = (p * t) >> 30;
    if (frac >= (UINT64_C(1) << 32)) frac = (UINT64_C(1) << 32) - 1u;
    return r | (int64_t)frac;
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_divq(int64_t a, int64_t b) {
    const uint64_t ua = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, ub = b < 0 ? 0 - (uint64_t)b : (uint64_t)b, most = UINT64_MAX >> 1;
    if (b == 0) return 0;
    uint64_t q = (ua >> 32) >= ub ? most : glean_div128(ua >> 32, ua << 32, ub);
    if (q > most) q = most;
    return (a < 0) != (b < 0) ? -(int64_t)q : (int64_t)q;
}
#endif
"

def headIeeeFloat : String := "#ifndef GLEAN_SAID_IEEE
#define GLEAN_SAID_IEEE
/* numbers the way a machine holds them. each word is the one answer the standard names */
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC optimize(\"fp-contract=off\")
#endif
static inline __attribute__((unused)) GLEAN_HD float glean_f(int64_t a) { const uint32_t u = (uint32_t)a; float f; __builtin_memcpy(&f, &u, 4); return f; }
static inline __attribute__((unused)) GLEAN_HD double glean_d(int64_t a) { const uint64_t u = (uint64_t)a; double f; __builtin_memcpy(&f, &u, 8); return f; }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_fb(float f) { uint32_t u; __builtin_memcpy(&u, &f, 4); return f != f ? INT64_C(0x7fc00000) : (int64_t)(int32_t)u; }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_db(double f) { uint64_t u; __builtin_memcpy(&u, &f, 8); return f != f ? INT64_C(0x7ff8000000000000) : (int64_t)u; }
#define GLEAN_FLOAT(n, T, get, e) static inline __attribute__((unused)) GLEAN_HD int64_t glean_##n(int64_t a, int64_t b) { const T x = get(a), y = get(b); return e; }
GLEAN_FLOAT(addf, float, glean_f, glean_fb(x + y)) GLEAN_FLOAT(subf, float, glean_f, glean_fb(x - y)) GLEAN_FLOAT(mulf, float, glean_f, glean_fb(x * y)) GLEAN_FLOAT(divf, float, glean_f, glean_fb(x / y))
GLEAN_FLOAT(remf, float, glean_f, glean_fb(__builtin_fmodf(x, y))) GLEAN_FLOAT(cmpf, float, glean_f, x < y ? -1 : x > y ? 1 : x == y ? 0 : 2)
GLEAN_FLOAT(addd, double, glean_d, glean_db(x + y)) GLEAN_FLOAT(subd, double, glean_d, glean_db(x - y)) GLEAN_FLOAT(muld, double, glean_d, glean_db(x * y)) GLEAN_FLOAT(divd, double, glean_d, glean_db(x / y))
GLEAN_FLOAT(remd, double, glean_d, glean_db(__builtin_fmod(x, y))) GLEAN_FLOAT(cmpd, double, glean_d, x < y ? -1 : x > y ? 1 : x == y ? 0 : 2)
static inline __attribute__((unused)) GLEAN_HD int64_t glean_fmaf(int64_t a, int64_t b, int64_t c) { return glean_fb(__builtin_fmaf(glean_f(a), glean_f(b), glean_f(c))); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_fmad(int64_t a, int64_t b, int64_t c) { return glean_db(__builtin_fma(glean_d(a), glean_d(b), glean_d(c))); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_sqrtd(int64_t a) { return glean_db(__builtin_sqrt(glean_d(a))); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ftod(int64_t a) { return glean_db((double)glean_f(a)); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_dtof(int64_t a) { return glean_fb((float)glean_d(a)); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_itof(int64_t a) { return glean_fb((float)(int32_t)a); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ltof(int64_t a) { return glean_fb((float)a); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_itod(int64_t a) { return glean_db((double)(int32_t)a); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ltod(int64_t a) { return glean_db((double)a); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ftoi(int64_t a) { const float x = glean_f(a); return x != x ? 0 : x >= 2147483648.0f ? INT32_MAX : x <= -2147483648.0f ? INT32_MIN : (int32_t)x; }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ftol(int64_t a) { const float x = glean_f(a); return x != x ? 0 : x >= 9223372036854775808.0f ? INT64_MAX : x <= -9223372036854775808.0f ? INT64_MIN : (int64_t)x; }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_dtoi(int64_t a) { const double x = glean_d(a); return x != x ? 0 : x >= 2147483648.0 ? INT32_MAX : x <= -2147483648.0 ? INT32_MIN : (int32_t)x; }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_dtol(int64_t a) { const double x = glean_d(a); return x != x ? 0 : x >= 9223372036854775808.0 ? INT64_MAX : x <= -9223372036854775808.0 ? INT64_MIN : (int64_t)x; }
#endif
"

def headWhole64 : String := "#ifndef GLEAN_SAID_WHOLE64
#define GLEAN_SAID_WHOLE64
/* pure-integer 64-bit exact intrinsics (0-float, 0-FMA, 0-libm, hardware __umul64hi on CUDA, __uint128_t on 64-bit CPU, exact 32-bit split on wasm32) */
static inline __attribute__((unused)) GLEAN_HD int64_t glean_addl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_subl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mull(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_shll(int64_t a, int64_t s) { return (int64_t)((uint64_t)a << (s & 63)); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_shrl(int64_t a, int64_t s) { return (int64_t)((uint64_t)a >> (s & 63)); }
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mulhi64(int64_t a, int64_t b) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
#if defined(__CUDA_ARCH__)
    return (int64_t)__umul64hi(ua, ub);
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__)
    return (int64_t)(((unsigned __int128)ua * (unsigned __int128)ub) >> 64);
#else
    const uint64_t a0 = (uint32_t)ua, a1 = ua >> 32, b0 = (uint32_t)ub, b1 = ub >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    return (int64_t)(p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32));
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mod_add(int64_t a, int64_t b, int64_t m) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b, um = (uint64_t)m;
    const uint64_t wrap = (uint64_t)(ua >= (um - ub));
    return (int64_t)(ua + ub - (um & (UINT64_C(0) - wrap)));
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_mod_sub(int64_t a, int64_t b, int64_t m) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b, um = (uint64_t)m;
    const uint64_t borrow = (uint64_t)(ua < ub);
    return (int64_t)(ua - ub + (um & (UINT64_C(0) - borrow)));
}
#endif
"

def headTrade : String := "#ifndef GLEAN_SAID_TRADE
#define GLEAN_SAID_TRADE
/* safe euclidean division/remainder (INT64_MIN UB-free) + exact power-of-two shift/mask trade */
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ediv(int64_t a, int64_t m, int64_t *rem) {
    int64_t q = a / m, r = a % m;
    if (r < 0) { r += m; q -= 1; }
    *rem = r;
    return q;
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ashr64(int64_t a, unsigned k) {
    return a < 0 ? (int64_t)(~((~(uint64_t)a) >> k)) : (int64_t)((uint64_t)a >> k);
}
#define GLEAN_TRADE_BODY(A, a, qa, r, m, B, b, qb, s, n) do { \\
    int64_t p_, q_; \\
    glean_true(!__builtin_mul_overflow((qa), (n), &p_) && !__builtin_add_overflow(p_, (s), &p_) && p_ == (A)p_); \\
    glean_true(!__builtin_mul_overflow((qb), (m), &q_) && !__builtin_add_overflow(q_, (r), &q_) && q_ == (B)q_); \\
    p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    glean_true(m_ > 0 && n_ > 0); \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_POS(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_BODY_FA(A, a, qa, r, m, B, b, qb, s, n) do { \\
    int64_t p_, q_; \\
    glean_true(!__builtin_mul_overflow((qb), (m), &q_) && !__builtin_add_overflow(q_, (r), &q_) && q_ == (B)q_); \\
    p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE_BODY_FB(A, a, qa, r, m, B, b, qb, s, n) do { \\
    int64_t p_, q_; \\
    glean_true(!__builtin_mul_overflow((qa), (n), &p_) && !__builtin_add_overflow(p_, (s), &p_) && p_ == (A)p_); \\
    p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE_BODY_FAB(A, a, qa, r, m, B, b, qb, s, n) do { \\
    const int64_t p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    const int64_t q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE_POS_FA(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_POS_FB(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_POS_FAB(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L_FA(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L_FB(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L_FAB(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R_FA(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R_FB(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R_FAB(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B_FA(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B_FB(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B_FAB(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#endif
"

def headBarrett : String := "#ifndef GLEAN_SAID_BARRETT
#define GLEAN_SAID_BARRETT
/* division-free 64-bit barrett modulo (proved exact by glean.barrett_mod_exact; clears OV7_BN_HOT_NONPOW2_MOD) */
static inline __attribute__((unused)) GLEAN_HD int64_t glean_bmod64(int64_t x, uint64_t m, uint64_t mu) {
    const uint64_t neg = (uint64_t)(x < 0);
    const uint64_t ax = neg ? (0u - (uint64_t)x) : (uint64_t)x;
#if defined(__CUDA_ARCH__)
    const uint64_t q = __umul64hi(ax, mu);
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__)
    const uint64_t q = (uint64_t)(((unsigned __int128)ax * (unsigned __int128)mu) >> 64);
#else
    const uint64_t a0 = (uint32_t)ax, a1 = ax >> 32, b0 = (uint32_t)mu, b1 = mu >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    const uint64_t q = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
    uint64_t r = ax - q * m;
    r -= m & (uint64_t)(-(int64_t)(r >= m));
    return neg ? -(int64_t)r : (int64_t)r;
}
/* division-free non-power-of-two ring wrap (eliminates hardware `%` in Reg.change under --opt) */
static inline __attribute__((unused)) GLEAN_HD int32_t glean_round_barrett(int32_t v, int64_t e, int32_t lo, int32_t m, uint64_t mu) {
    int64_t s = (int64_t)v + glean_bmod64(e, (uint64_t)(uint32_t)m, mu);
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
#endif
"

def headBitOps : String := "#ifndef GLEAN_SAID_BITOPS
#define GLEAN_SAID_BITOPS
/* freestanding exact integer bit-ops (0-libm, 0-import wasm32, single-insn PTX SHF/CLZ on CUDA) */
static inline __attribute__((unused)) GLEAN_HD int64_t glean_rotl32(int64_t a, int64_t r) {
    const uint32_t x = (uint32_t)a, s = (uint32_t)r & 31u;
#ifdef __CUDA_ARCH__
    return (int64_t)(uint64_t)__funnelshift_l(x, x, s);
#else
    return (int64_t)(uint64_t)((x << s) | (x >> ((32u - s) & 31u)));
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_rotr32(int64_t a, int64_t r) {
    const uint32_t x = (uint32_t)a, s = (uint32_t)r & 31u;
#ifdef __CUDA_ARCH__
    return (int64_t)(uint64_t)__funnelshift_r(x, x, s);
#else
    return (int64_t)(uint64_t)((x >> s) | (x << ((32u - s) & 31u)));
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_rotl64(int64_t a, int64_t r) {
    const uint64_t x = (uint64_t)a; const uint32_t s = (uint32_t)r & 63u;
#ifdef __CUDA_ARCH__
    const uint32_t lo = (uint32_t)x, hi = (uint32_t)(x >> 32);
    const uint32_t a0 = (s & 32u) ? hi : lo, b0 = (s & 32u) ? lo : hi;
    const uint32_t out_hi = __funnelshift_l(a0, b0, s);
    const uint32_t out_lo = __funnelshift_l(b0, a0, s);
    return (int64_t)(((uint64_t)out_hi << 32) | (uint64_t)out_lo);
#else
    return (int64_t)((x << s) | (x >> ((64u - s) & 63u)));
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_rotr64(int64_t a, int64_t r) {
    const uint64_t x = (uint64_t)a; const uint32_t s = (uint32_t)r & 63u;
#ifdef __CUDA_ARCH__
    const uint32_t lo = (uint32_t)x, hi = (uint32_t)(x >> 32);
    const uint32_t a0 = (s & 32u) ? hi : lo, b0 = (s & 32u) ? lo : hi;
    const uint32_t out_lo = __funnelshift_r(a0, b0, s);
    const uint32_t out_hi = __funnelshift_r(b0, a0, s);
    return (int64_t)(((uint64_t)out_hi << 32) | (uint64_t)out_lo);
#else
    return (int64_t)((x >> s) | (x << ((64u - s) & 63u)));
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_clz32(int64_t a) {
    const uint32_t x = (uint32_t)a;
#ifdef __CUDA_ARCH__
    return (int64_t)__clz((int)x);
#else
    return x == 0u ? 32 : (int64_t)__builtin_clz(x);
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_clz64(int64_t a) {
    const uint64_t x = (uint64_t)a;
#ifdef __CUDA_ARCH__
    return (int64_t)__clzll((long long)x);
#else
    return x == 0ULL ? 64 : (int64_t)__builtin_clzll(x);
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ctz32(int64_t a) {
    const uint32_t x = (uint32_t)a;
#ifdef __CUDA_ARCH__
    return (int64_t)__clz((int)__brev(x));
#else
    return x == 0u ? 32 : (int64_t)__builtin_ctz(x);
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_ctz64(int64_t a) {
    const uint64_t x = (uint64_t)a;
#ifdef __CUDA_ARCH__
    return (int64_t)__clzll((long long)__brevll(x));
#else
    return x == 0ULL ? 64 : (int64_t)__builtin_ctzll(x);
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_popc32(int64_t a) {
    const uint32_t x = (uint32_t)a;
#ifdef __CUDA_ARCH__
    return (int64_t)__popc(x);
#else
    return (int64_t)__builtin_popcount(x);
#endif
}
static inline __attribute__((unused)) GLEAN_HD int64_t glean_popc64(int64_t a) {
    const uint64_t x = (uint64_t)a;
#ifdef __CUDA_ARCH__
    return (int64_t)__popcll(x);
#else
    return (int64_t)__builtin_popcountll(x);
#endif
}
#endif
"

def headEnd : String := ""
def head : String := headBase ++ headFixedQ ++ headIeeeFloat ++ headWhole64 ++ headTrade ++ headBarrett ++ headBitOps ++ headEnd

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
      let r := p.decl.reg a; let line := r.change o (fill r.place r.index (cs p [] [] false i)) (e.c p [] [] false)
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

def St.losesIn (p : Place) (s : St) : Option String :=
  (s.loses p).orElse fun _ =>
    (meets s.writes p.sharedNames).map fun a => s!"{a} is shared: an immutable N4 slab may be read but never written"

/-! ### a closed world -/

mutual
def Ex.calls : Ex → List String | .num _ | .var _ => [] | .at _ i => callss i | .seen f i => f :: callss i
def callss : List Ex → List String | [] => [] | e :: l => e.calls ++ callss l
end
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
/-- why a world is not what it says it is -/
def Place.wrong (p : Place) : Option String :=
  if p.nested && (!p.closed || !cursorFits p.regs) then
    some s!"{p.name} needs a closed cursor of 1 to 4096 bytes with one or two places per register, and one address for a register of the nest"
  else match p.fns.find? (·.body.reads ≠ []) with
  | some f => some s!"{f.name} reads a register. a fn is worked out from numbers alone"
  | none =>
    match p.shared.find? (fun (r, n) => n = [] || r.clock.isSome) with
    | some (r, _) => some s!"{r.name} is shared: it must give its sizes and have no clock"
    | none =>
      match meets (p.regs.map (·.1.name)) p.sharedNames with
      | some a => some s!"{a} is named in both registers and shared"
      | none =>
        if !p.closed then none
        else if !p.tables.isEmpty || !p.looks.isEmpty then some s!"{p.name} is closed: it has no tables and no looks. what a look found is a law, done and undone"
        else match p.regs.find? (fun (r, n) => n = [] && !p.lent.contains r.name && !p.nests.contains r.name) with
          | some (r, _) => some s!"{p.name} is closed: {r.name} is laid here, with how many of it there are, or it is lent"
          | none => ((((callss (p.fns.map (·.body))).filter (!written p ·)).head?).map fun f => s!"{p.name} is closed, and {f} is not written in glean. say it under fns").orElse fun _ =>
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

syntax gsize := ident (" < " gex:51)?
syntax gclock := &" struck" &" at " gex &" from " "-"? num
syntax greg := atomic(ident noWs "[") gsize,* "]" " : " gty (&" is " str)? (&" lent")? (gclock)?
syntax gtable := atomic(ident noWs "(") ident,* ")" &" is " str (&" all " str)?
syntax glook := atomic(ident noWs "(") ident,* ")" &" is " str (&" of " ident,+)? &" makes " ident,+
syntax gfn := atomic(ident noWs "(") ident,* ")" " = " gex
syntax ident : gty
syntax "-"? num "..<" num (&" as " ident)? : gty
syntax (docComment)? "world " ident (&" closed")? (&" nested")? (&" soa")? (&" extends " ident)? " where" &" registers" (ppLine colGt greg)* (&" shared" (ppLine colGt greg)*)? (&" fns" (ppLine colGt gfn)*)? (&" tables" (ppLine colGt gtable)*)? (&" looks" (ppLine colGt glook)*)? : command
syntax (docComment)? "law " ident " of " ident str gst : command
syntax (docComment)? "law " ident noWs "(" ident,* ")" " of " ident gst : command

instance : Lean.Quote Int where
  quote | .ofNat n => Lean.Syntax.mkCApp ``Int.ofNat #[Lean.quote n] | .negSucc n => Lean.Syntax.mkCApp ``Int.negSucc #[Lean.quote n]
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? world $w:ident $[closed%$cl]? $[nested%$nw]? $[soa%$so]? $[extends $base:ident]? where registers $[$rs:greg]* $[shared $[$shs:greg]*]? $[fns $[$fs:gfn]*]? $[tables $[$ts:gtable]*]? $[looks $[$ls:glook]*]?) => do
    let str (x : Ident) : TSyntax `term := quote (toString x.getId)
    if nw.isSome && cl.isSome then throwErrorAt w "nested already closes the world. write world name nested where"
    let mut regs : Array (TSyntax `term) := #[]
    let mut counts : Array (TSyntax `term) := #[]
    for r in rs do
      let `(greg| $a:ident[$is:gsize,*] : $ty:gty $[is $pl:str]? $[lent%$ln]? $[$ck:gclock]?) := r | throwErrorAt r "a register is written  name[places] : numbers"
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
      let mut dimNames : List String := []
      for i in is.getElems do
        let `(gsize| $x:ident $[< $n:gex]?) := i | throwErrorAt i "a place is a name, or a name and how many there are"
        if nw.isSome then
          let why := s!"{a.getId} needs the literal extent 1 or 2 in a nested cursor"
          match n with
          | none => ofNest := true
          | some extent =>
            let `(gex| $size:num) := extent | throwErrorAt w why
            unless size.getNat == 1 || size.getNat == 2 do throwErrorAt w why
        names := names.push (str x); dimNames := dimNames ++ [toString x.getId]; one := s!"${x.getId}"
        if let some n := n then
          sizes := sizes.push (← `(Ex.c ⟨"", [], [], [], [], false, false, [], false, []⟩ [] [] false (ex! $n)))
          many := many.push (← `(Ex.count (ex! $n)))
      let useSoa := so.isSome && dimNames.length == 2 && pl.isNone && ln.isNone && nw.isNone
      let ordDims := if useSoa then dimNames.reverse else dimNames
      plain := String.join (ordDims.map fun nm => s!"[${nm}]")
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
    let mut shRegs : Array (TSyntax `term) := #[]
    for r in shs.getD #[] do
      if nw.isSome then throwErrorAt r "nested worlds cannot declare shared slabs"
      let `(greg| $a:ident[$is:gsize,*] : $ty:gty $[is $pl:str]? $[lent%$ln]? $[$ck:gclock]?) := r | throwErrorAt r "a shared slab is written  name[places] : numbers"
      if ln.isSome || ck.isSome then throwErrorAt r s!"{a.getId} is shared: an immutable N4 slab cannot be lent or clocked"
      let mut names : Array (TSyntax `term) := #[]; let mut sizes : Array (TSyntax `term) := #[]; let mut plain := ""
      let mut dimNames : List String := []
      for i in is.getElems do
        let `(gsize| $x:ident $[< $n:gex]?) := i | throwErrorAt i "a place is a name, or a name and how many there are"
        names := names.push (str x); dimNames := dimNames ++ [toString x.getId]
        if let some n := n then sizes := sizes.push (← `(Ex.c ⟨"", [], [], [], [], false, false, [], false, []⟩ [] [] false (ex! $n)))
      let useSoa := so.isSome && dimNames.length == 2 && pl.isNone
      let ordDims := if useSoa then dimNames.reverse else dimNames
      plain := String.join (ordDims.map fun nm => s!"[${nm}]")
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
      let place : TSyntax `term := match pl with | some p => ⟨p.raw⟩ | none => quote (s!"sh->{a.getId}" ++ plain)
      shRegs := shRegs.push (← `((Reg.mk $(str a) $ring [$names,*] none $(quote type) $place, [$sizes,*])))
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
    match base with
    | some b =>
        elabCommand (← `(def $w : Place := ⟨$(str w), ($b).regs ++ [$regs,*], ($b).tables ++ [$tabs,*], ($b).looks ++ [$looks,*], ($b).fns ++ [$fns,*], $(quote (cl.isSome || nw.isSome)), $(quote nw.isSome), ($b).counts ++ [$counts,*], $(quote so.isSome), ($b).shared ++ [$shRegs,*]⟩))
    | none =>
        elabCommand (← `(def $w : Place := ⟨$(str w), [$regs,*], [$tabs,*], [$looks,*], [$fns,*], $(quote (cl.isSome || nw.isSome)), $(quote nw.isSome), [$counts,*], $(quote so.isSome), [$shRegs,*]⟩))
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(Place.wrong $w)) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt w m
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
def Law.print (l : Law) (emitCuda : Bool := false) (optMode : Bool := false) (cudaOcc : Bool := false) : String :=
  l.step.print l.place l.name l.args emitCuda optMode cudaOcc
def jstr (s : String) : String := "\"" ++ ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n" ++ "\""
def jlist (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"
def fixedQNames : List String := ["mulq", "divq", "sqrtq", "log2q", "hypq", "rootq"]
def ieeeNames : List String := ["addf", "subf", "mulf", "divf", "remf", "cmpf", "fmaf",
  "addd", "subd", "muld", "divd", "remd", "cmpd", "fmad", "sqrtd",
  "ftod", "dtof", "itof", "ltof", "itod", "ltod", "ftoi", "ftol", "dtoi", "dtol"]
def whole64Names : List String := ["addl", "subl", "mull", "shll", "shrl", "mulhi64", "mod_add", "mod_sub"]
def bitOpNames : List String := ["rotl32", "rotr32", "rotl64", "rotr64", "clz32", "clz64", "ctz32", "ctz64", "popc32", "popc64"]

mutual
def Ex.hasBarrettMod : Ex → Bool
  | .num _ | .var _ => false
  | .at _ i => hasBarrettMods i
  | .seen "%" [lhs, .num m] => (barrettMu m).isSome || lhs.hasBarrettMod
  | .seen _ i => hasBarrettMods i
def hasBarrettMods : List Ex → Bool
  | [] => false
  | e :: l => e.hasBarrettMod || hasBarrettMods l
end

/-- demand-driven minimal runtime header: emits only helper slices actually referenced by the world and its laws,
    guaranteeing 0-libm, 0-FMA, and 0-import wasm32 cleanliness for all integer and fixed-point worlds. -/
def headFor (p : Place) (laws : List Law) (optMode : Bool := false) : String :=
  if p.name == "glean_machine" then head
  else
  let allExs :=
    (laws.map fun l => l.step.exs).flatten ++
    (p.regs.filterMap fun (r, _) => r.clock.map (·.2)) ++
    (p.fns.map (·.body))
  let allCalls := callss allExs
  let needFixed := allCalls.any fixedQNames.contains
  let needIeee := allCalls.any ieeeNames.contains
  let needWhole64 := allCalls.any whole64Names.contains
  let needBitOps := allCalls.any bitOpNames.contains
  let needTrade := laws.any fun l => l.step.hasTrade
  let needRingBarrett := p.regs.any fun (r, _) => !whole r && !(bits r && r.ring.lo == 0) && (barrettMu r.ring.m).isSome
  let needBarrett := optMode && (hasBarrettMods allExs || needRingBarrett)
  headBase ++ (if needFixed then headFixedQ else "") ++ (if needIeee then headIeeeFloat else "") ++
    (if needWhole64 then headWhole64 else "") ++ (if needBitOps then headBitOps else "") ++
    (if needTrade then headTrade else "") ++ (if needBarrett then headBarrett else "") ++ headEnd

/-! ### wave f1: fail-closed pure-lean `SISL` L1 incremental vault verifier & IR exporter -/

private def u32le (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

private def u64le (b : ByteArray) (off : Nat) : UInt64 :=
  (u32le b off).toUInt64 ||| ((u32le b (off + 4)).toUInt64 <<< 32)

private def rotl32u (x r : UInt32) : UInt32 :=
  (x <<< r) ||| (x >>> (32 - r))

private def mix64u (x k : UInt64) : UInt64 :=
  let x1 := (x ^^^ k) * 0xbf58476d1ce4e5b9
  let x2 := (x1 ^^^ (x1 >>> 30)) * 0x94d049bb133111eb
  x2 ^^^ (x2 >>> 31)

private def carrierMac32 (w0 w1 w2 idx dom : UInt32) (k0 k1 : UInt64) : UInt32 := Id.run do
  let mut a : UInt32 := w0 ^^^ (k0 &&& 0xffffffff).toUInt32 ^^^ idx
  let mut b : UInt32 := w1 ^^^ (k0 >>> 32).toUInt32 ^^^ dom
  let mut c : UInt32 := w2 ^^^ (k1 &&& 0xffffffff).toUInt32 ^^^ 0x9e3779b9
  let mut d : UInt32 := (k1 >>> 32).toUInt32 ^^^ (idx * 0x85ebca6b)
  for _ in [:4] do
    a := a + b; d := rotl32u (d ^^^ a) 16
    c := c + d; b := rotl32u (b ^^^ c) 12
    a := a + b; d := rotl32u (d ^^^ a) 8
    c := c + d; b := rotl32u (b ^^^ c) 7
  return a ^^^ b ^^^ c ^^^ d

private def headerMac32 (magic dom ep cnt flags : UInt32) (k0 k1 dlo dhi : UInt64) : UInt32 :=
  let m0 := mix64u ((magic.toUInt64 <<< 32) ||| dom.toUInt64) k0
  let m1 := m0 ^^^ mix64u ((ep.toUInt64 <<< 32) ||| cnt.toUInt64) k1
  let m2 := m1 ^^^ mix64u dlo (k0 ^^^ 0x9e3779b97f4a7c15)
  let m3 := m2 ^^^ mix64u dhi (k1 ^^^ 0xbf58476d1ce4e5b9)
  let m4 := m3 ^^^ mix64u flags.toUInt64 (k0 ^^^ k1)
  (m4 ^^^ (m4 >>> 32)).toUInt32

/-- verify a binary `SISL` `L1` incremental sealed rule vault (`SsIncSealHeader64` + `SsIncCarrier16[N]`)
    fail-closed in pure Lean: returns `some (epoch, activeRules)` iff header MAC, every carrier MAC32,
    and the 128-bit additive slab digest all match bit-for-bit! -/
def verifyOptVault (b : ByteArray) : Option (Nat × Nat) := Id.run do
  if b.size < 64 then return none
  let magic := u32le b 0
  if magic != 0x4c534953 then return none
  let dom   := u32le b 4
  let ep    := u32le b 8
  let cnt   := u32le b 12
  let k0    := u64le b 16
  let k1    := u64le b 24
  let dlo   := u64le b 32
  let dhi   := u64le b 40
  let hmac  := u32le b 48
  let flags := u32le b 52
  let rsv   := u64le b 56
  if rsv != 0 || cnt == 0 || cnt > 1048576 || b.size != 64 + cnt.toNat * 16 then return none
  if headerMac32 magic dom ep cnt flags k0 k1 dlo dhi != hmac then return none
  let mut sumLo : UInt64 := 0
  let mut sumHi : UInt64 := 0
  let mut active : Nat := 0
  for i in [:cnt.toNat] do
    let off := 64 + i * 16
    let w0 := u32le b off
    let w1 := u32le b (off + 4)
    let w2 := u32le b (off + 8)
    let w3 := u32le b (off + 12)
    let iu := i.toUInt32
    if carrierMac32 w0 w1 w2 iu dom k0 k1 != w3 then return none
    if w0 != 0 || w1 != 0 then active := active + 1
    let p0 := (w1.toUInt64 <<< 32) ||| w0.toUInt64
    let p1 := (w3.toUInt64 <<< 32) ||| w2.toUInt64
    let tag := (dom.toUInt64 <<< 32) ||| iu.toUInt64
    let clo := mix64u (p0 ^^^ tag) (k0 ^^^ 0x243f6a8885a308d3) ^^^ mix64u p1 (k1 ^^^ 0x13198a2e03707344)
    let chi := mix64u (p1 ^^^ (tag * 0x9e3779b97f4a7c15)) (k1 ^^^ 0xa4093822299f31d0) ^^^ mix64u p0 (k0 ^^^ 0x082efa98ec4e6c89)
    sumLo := sumLo + clo
    sumHi := sumHi + chi
  if sumLo != dlo || sumHi != dhi then return none
  return some (ep.toNat, active)

/-- export compact machine-readable JSON basic-block IR for `glean-opt` GPU search. -/
def exportLawIR (p : Place) (laws : List Law) (optMode : Bool) : String :=
  let entries := laws.map fun l =>
    let st := if optMode then l.step.optimize p.decl else l.step
    s!"\{\"name\": {jstr l.name}, \"alu\": {st.aluCount}, \"mem\": {st.memCount}, \"roofline\": {jstr st.rooflineRegime}, \"indep\": {st.indepCount p.decl}, \"flat_steps\": {st.flat.length}, \"rungs\": {st.rungs}}"
  s!"\{\"world\": {jstr p.name}, \"closed\": {p.closed}, \"laws\": {jlist entries}}\n"

/-- what a world is, for whoever has to know that all of it was written here: its registers and how they are laid, its laws, and
everything it takes from c that glean did not print. in a closed world that last list is empty, and it could not be otherwise -/
def Place.seal (p : Place) (above : String) (laws : List Law) (optMode : Bool := false) (cudaOcc : Bool := false)
    (vaultInfo : Option (Nat × Nat) := none) : String :=
  let regs := p.regs.map fun (r, n) => s!"\{\"name\": {jstr r.name}, \"type\": {jstr r.type}, \"from\": {r.ring.lo}, \"numbers\": {r.ring.m}, \"laid\": {jlist (n.map jstr)}}"
  let foreign := (if above == "" then [] else [above]) ++ (p.regs.filter fun (r, n) => n = [] && !p.lent.contains r.name && !p.nests.contains r.name).map (·.1.place) ++ p.tables.map (·.place) ++ p.looks.map (·.call)
    ++ laws.filterMap (fun l => if l.named then none else some l.args) ++ ((laws.map fun l => p.asks l.step).flatten).eraseDups
  let said := laws.map fun l =>
    let st := if optMode then l.step.optimize p.decl else l.step
    let roof := if optMode then s!", \"roofline\": {jstr st.rooflineRegime}" else ""
    s!"\{\"name\": {jstr l.name}, \"given\": {jstr l.args}, \"rungs\": {st.rungs}, \"indep\": {st.indepCount p.decl}, \"borrows\": {st.lends.length}, \"strung\": {(st.lends.filter fun (a, s) => s.strung p.decl a && s.back.strung p.decl a).length}, \"asks\": {jlist ((p.asks st).map jstr)}{roof}}"
  let layout := if p.nested then s!" \"nested\": true, \"cursor_bytes\": {cursorBytes p.regs}, \"nest\": {jlist (p.nests.map jstr)}," else ""
  let shRegs := p.shared.map fun (r, n) => s!"\{\"name\": {jstr r.name}, \"type\": {jstr r.type}, \"from\": {r.ring.lo}, \"numbers\": {r.ring.m}, \"laid\": {jlist (n.map jstr)}}"
  let shField := if shRegs.isEmpty then "" else s!",\n \"shared\": {jlist shRegs}"
  let occField := if cudaOcc then " \"cuda_occ\": true," else ""
  let vaultField := match vaultInfo with
    | some (ep, k) => s!" \"vault_verified\": true, \"vault_epoch\": {ep}, \"vault_rules\": {k},"
    | none => ""
  s!"\{\"glean\": \"0.10.1\", \"world\": {jstr p.name}, \"closed\": {p.closed},{layout}{occField}{vaultField} \"bytes\": {jstr p.bytes},\n \"registers\": {jlist regs}{shField},\n \"lent\": {jlist (p.lent.map jstr)},\n \"fns\": {jlist (p.fns.map (jstr ·.name))},\n \"laws\": {jlist said},\n \"foreign\": {jlist (foreign.map jstr)}}"
/-- a whole file of c: what stands above it, the memory, and the laws. asked for its seal, it says what it is instead.
    if `GLEAN_SEAL_OUT` is set, writes the seal there alongside printing c (or writing c to `GLEAN_OUT`).
    if `GLEAN_CUDA` is set, also emits portable sm_75/sm_86 CUDA kernels for `St.indep`-certified laws.
    if `GLEAN_CUDA_OCC` is set (or both `GLEAN_CUDA` and `GLEAN_OPT`), adds `GLEAN_CUDA_LAUNCH_BOUNDS` (`<= 40` regs `sm_86`, `<= 64` regs `sm_75`).
    if `GLEAN_OPT` is set, applies wave o1+o2 proof-carrying optimization (`St.optimize`, Barrett `%`, static trade elision).
    if `GLEAN_OPT_VAULT` is set, verifies the `SISL` `L1` incremental sealed rule vault fail-closed before emission.
    if `GLEAN_EXPORT_IR` is set, writes basic-block IR JSON for `glean-opt` RTX 3070 search. -/
def speak (above : String) (p : Place) (laws : List Law) : IO Unit := do
  if p.nested then
    if let some m := p.wrong then throw (IO.userError m)
    unless above.isEmpty do throw (IO.userError s!"{p.name} is nested. keep the C preamble empty")
    for l in laws do
      unless l.place.nested && l.place.name == p.name do
        throw (IO.userError s!"{l.name} must belong to the nested world {p.name}")
      if let some m := p.shut l.step l.named then throw (IO.userError m)
  let optMode := (← IO.getEnv "GLEAN_OPT").isSome
  let emitCuda := (← IO.getEnv "GLEAN_CUDA").isSome
  let cudaOcc := (← IO.getEnv "GLEAN_CUDA_OCC").isSome || (emitCuda && optMode)
  let mut vaultInfo : Option (Nat × Nat) := none
  if let some vp := (← IO.getEnv "GLEAN_OPT_VAULT") then
    let bytes ← IO.FS.readBinFile vp
    match verifyOptVault bytes with
    | some info => vaultInfo := some info
    | none => throw <| IO.userError s!"glean-opt vault failed SISL L1 verification (fail-closed): {vp}"
  if let some irPath := (← IO.getEnv "GLEAN_EXPORT_IR") then
    IO.FS.writeFile irPath (exportLawIR p laws optMode)
  if (← IO.getEnv "GLEAN_SEAL").isSome then
    IO.println (p.seal above laws optMode cudaOcc vaultInfo)
  else
    let bound := if p.nested then s!"_Static_assert(sizeof({p.name}) <= 4096, \"nested cursor exceeds 4096 bytes\");\n" else ""
    let nest := if p.nests.isEmpty then "" else "/* a register of the nest has a place at every address. it is known by its name, the cursor reaches it through these two, and whoever holds the nest says them */\n#include <stdint.h>\nuint64_t glean_nest_get(const void *cursor, uint64_t name, uint64_t at);\nuint64_t *glean_nest_put(void *cursor, uint64_t name, uint64_t at);\n"
    let code := nest ++ headFor p laws optMode ++ above ++ p.print optMode ++ bound ++ String.join (laws.map (Law.print · emitCuda optMode cudaOcc))
    if let some outPath := (← IO.getEnv "GLEAN_OUT") then
      IO.FS.writeFile outPath code
    else
      IO.print code
    if let some sealPath := (← IO.getEnv "GLEAN_SEAL_OUT") then
      IO.FS.writeFile sealPath (p.seal above laws optMode cudaOcc vaultInfo ++ "\n")

open Lean Elab Command Term Meta in
/-- a law under its name: the step, why it is refused if it is, and otherwise its theorems and its c -/
def lawCmd (n w : Ident) (args : TSyntax `term) (named : Bool) (params : Array String) (s : TSyntax `gst) : CommandElabM Unit := do
  let said := mkIdentFrom n (n.getId ++ `c)
  let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
  elabCommand (← `(def $n : St := st! $w $s))
  let why ← liftTermElabM do
    let e ← Term.elabTerm (← `(St.losesIn $w $n)) (some ty)
    unsafe evalExpr (Option String) ty (← instantiateMVars e)
  if let some m := why then throwErrorAt s "this law would lose something\n  {m}"
  let out ← liftTermElabM do
    let e ← Term.elabTerm (← `(Place.shut $w $n $(quote named))) (some ty)
    unsafe evalExpr (Option String) ty (← instantiateMVars e)
  if let some m := out then throwErrorAt s "this law is not of its world\n  {m}"
  let hasShared ← liftTermElabM do
    let bty := Lean.mkConst ``Bool
    let e ← Term.elabTerm (← `(!(Place.shared $w).isEmpty)) (some bty)
    unsafe evalExpr Bool bty (← instantiateMVars e)
  elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `loses_nothing)) : St.ok (Place.decl $w) $n = true := by decide +kernel))
  if hasShared then
    elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `keeps_shared)) : apart (St.writes $n) (Place.sharedNames $w) = true := by decide +kernel))
  elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `returns)) (L : Looks) (r : Names) (t : Tables) (v : World) (f : (Place.decl $w).fits v) (h : St.sound (Place.decl $w) L r t $n v) :
    St.run (Place.decl $w) L r t (St.back $n) (St.run (Place.decl $w) L r t $n v) = v := returns _ L $n $(mkIdentFrom n (n.getId ++ `loses_nothing)) r t v f h))
  elabCommand (← `(def $said : Law := ⟨$(quote (toString n.getId)), $w, $args, $n, $(quote named), $(quote params.toList)⟩))
/-- a part: a step under a name, done and undone inside laws. it is checked in every law that does it -/
syntax (docComment)? "part " ident " of " ident gst : command
open Lean Elab Command in
elab_rules : command
  | `($[$_:docComment]? part $n:ident of $w:ident $s:gst) => do elabCommand (← `(def $n : St := st! $w $s))
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? law $n:ident of $w:ident $args:str $s:gst) => lawCmd n w ⟨args.raw⟩ false #[] s
  | `($[$_:docComment]? law $n:ident($ps:ident,*) of $w:ident $s:gst) => do
    let hasShared ← liftTermElabM do
      let bty := Lean.mkConst ``Bool
      let e ← Term.elabTerm (← `(!(Place.shared $w).isEmpty)) (some bty)
      unsafe evalExpr Bool bty (← instantiateMVars e)
    let shArg := if hasShared then s!", const {w.getId}_shared *GLEAN_RESTRICT sh" else ""
    let wArg := if hasShared then s!"{w.getId} *GLEAN_RESTRICT w" else s!"{w.getId} *w"
    lawCmd n w (quote (s!"{wArg}{shArg}" ++ String.join (ps.getElems.toList.map fun p => s!", int64_t {cname (toString p.getId)}"))) true (ps.getElems.map fun p => toString p.getId) s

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
def wrongs (laws : List Law) (xs : List String) : List Jo → Option String | [] => none | j :: l => (j.wrong laws xs).orElse fun _ => wrongs laws xs l
end

declare_syntax_cat gjo (behavior := both)
syntax ident noWs "(" gex,* ")" : gjo
syntax &"back " ident noWs "(" gex,* ")" : gjo
syntax &"each " ident " < " gex:51 "{" gjo* "}" : gjo
syntax gex:51 &" times " "{" gjo* "}" : gjo
syntax &"round " "{" gjo* "}" : gjo
syntax "jo!" gjo : term
open Lean in
macro_rules
  | `(jo! $n:ident($a,*)) => `(Jo.go $(quote (toString n.getId)) false [$[ex! $a],*])
  | `(jo! back $n:ident($a,*)) => `(Jo.go $(quote (toString n.getId)) true [$[ex! $a],*])
  | `(jo! each $x:ident < $n { $s* }) => `(Jo.each $(quote (toString x.getId)) (ex! $n) [$[jo! $s],*])
  | `(jo! $n:gex times { $s* }) => `(Jo.each "" (ex! $n) [$[jo! $s],*])
  | `(jo! round { $s* }) => `(Jo.round [$[jo! $s],*])
open Lean in
/-- the laws a journey names, where they stand in it -/
partial def joLaws : TSyntax `gjo → Array Ident
  | `(gjo| $n:ident($_,*)) => #[n]
  | `(gjo| back $n:ident($_,*)) => #[n]
  | `(gjo| each $_:ident < $_ { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | `(gjo| $_:gex times { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | `(gjo| round { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | _ => #[]
/-- a journey under its name. every law it does has to be written here, closed, and given as many numbers as it takes -/
syntax (docComment)? "journey " ident "{" gjo* "}" : command
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? journey $n:ident { $s:gjo* }) => do
    let mut laws : Array Ident := #[]
    for q in s do
      for x in joLaws q do
        unless (← getEnv).contains (x.getId ++ `c) do throwErrorAt x "{x.getId} is not a law that is written here"
        unless laws.any (·.getId == x.getId) do laws := laws.push x
    let cs : Array (TSyntax `term) := laws.map fun x => ⟨(mkIdentFrom x (x.getId ++ `c)).raw⟩
    elabCommand (← `(def $n : Journey := ⟨$(quote (toString n.getId)), [$[jo! $s],*]⟩))
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(wrongs [$cs,*] [] (Journey.steps $n))) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt n m

/-! ### what the machine is handed

a program as it was checked: its worlds with every register and how it is laid, its laws with the way back the kernel made of each,
and its journeys. the machine reads this and nothing else, so it does a law's way back without making one. -/

def version : String := "0.10.1"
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
def jos : List Jo → List String | [] => [] | j :: l => j.j :: jos l
end
def regsJ (p : Place) : Layout → List (List Int) → List String
  | [], _ => []
  | (r, n) :: l, cs =>
    s!"\{\"name\": {jstr r.name}, \"key\": \"{nestName r.name}\", \"type\": {jstr r.type}, \"from\": \"{r.ring.lo}\", \"numbers\": \"{r.ring.m}\", \"index\": {jlist (r.index.map jstr)}, \"laid\": {jlist ((cs.headD []).map toString)}, \"own\": {decide (n ≠ [])}, \"lent\": {p.lent.contains r.name}, \"nest\": {p.nests.contains r.name}, \"clock\": {match r.clock with | some (z, e) => s!"[\"{z}\", {e.j}]" | none => "null"}}" :: regsJ p l cs.tail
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

def nowhere : Place := ⟨"", [], [], [], [], false, false, [], false, []⟩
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
  | .round body => s!"{d}\{\n{d}    const uint64_t was{k} = glean_m.root[0];\n{jocs laws (d ++ "    ") back (k + 1) (if back then body.reverse else body)}{d}    glean_lost += glean_m.root[0] != was{k};\n{d}}\n"
partial def jocs (laws : List Law) (d : String) (back : Bool) (k : Nat) : List Jo → String
  | [] => "" | j :: l => j.c laws d back k ++ jocs laws d back k l
end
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
  let goes := String.join (journeys.map fun j =>
    s!"static int glean_journey_{j.name}(void) \{\n    glean_count = 0; glean_lost = 0;\n{jocs laws "    " false 0 j.steps}    const uint64_t seen = glean_m.seen[0], count = glean_count;\n{jocs laws "    " true 0 j.steps.reverse}"
    ++ s!"    const int ok = !glean_lost && !glean_m.root[0] && !glean_m.clock[0] && !glean_m.seen[0] && !glean_standing(){if reaches.isEmpty then "" else " && !glean_nest_kept(glean_n)"};\n"
    ++ s!"    printf(\"{j.name}: %llu instructions, seen %016llx, %s\\n\", (unsigned long long)count, (unsigned long long)seen, ok ? \"returned\" : \"LOST\");\n    return !ok;\n}\n")
  let main := "int main(void) {\n    int bad = 0;\n" ++ (if reaches.isEmpty then "" else "    glean_n = glean_nest_new();\n" ++ String.join (reaches.map fun p => s!"    glean_nest_bind(&glean_w_{p.name}, glean_n);\n"))
    ++ String.join (journeys.map fun j => s!"    bad |= glean_journey_{j.name}();\n") ++ "    return bad;\n}\n"
  IO.print (top ++ head ++ said ++ "#include \"glean_machine.inc\"\n#include <stdio.h>\n#include <string.h>\n"
    ++ "static uint64_t glean_fold64(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }\n"
    ++ stands ++ "static glean_machine glean_m; static uint64_t glean_count; static int glean_lost;\n" ++ (if reaches.isEmpty then "" else "static glean_nest *glean_n;\n")
    ++ standing
    ++ "static void glean_stepped(int back) {\n    const uint64_t delta = glean_standing() ^ glean_m.root[0];\n    if (back) glean_step_back(&glean_m, (int64_t)delta); else { glean_step(&glean_m, (int64_t)delta); glean_count++; }\n}\n"
    ++ goes ++ main)

/-- Emit an incremental shadow-diff world digest function for `--journey-aot`:
    skips unchanged cells word-for-word and updates `glean_h_<world>` in a 4x-unrolled pass,
    preserving 100% bit-exact parity with `machine.c`'s `standing()` / `seen` digest. -/
private def aotStandWorld (p : Place) : String :=
  let key := nestName p.name
  let regLoops := String.join ((laidAt p.regs p.counts 0).map fun (r, off, cells) =>
    if (r.octets == 4 || r.octets == 8) && cells >= 4 then
      let ut := if r.octets == 4 then "uint32_t" else "uint64_t"
      let sc := r.octets
      let tail :=
        if cells % 4 == 0 then ""
        else
          s!"        for (; i < {cells}; i++) \{\n" ++
          s!"            const {ut} nv = cur[i], ov = old[i];\n" ++
          s!"            if (nv != ov) \{ old[i] = nv; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {sc}); h ^= (ov ? glean_fold64(a, ov) : 0) ^ (nv ? glean_fold64(a, nv) : 0); }\n" ++
          s!"        }\n"
      s!"    \{\n" ++
      s!"        const {ut} *cur = (const {ut} *)(p + {off});\n" ++
      s!"        {ut} *old = ({ut} *)(s + {off});\n" ++
      s!"        size_t i = 0; uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;\n" ++
      s!"        for (; i + 4 <= {cells}; i += 4) \{\n" ++
      s!"            const {ut} n0 = cur[i], o0 = old[i], n1 = cur[i+1], o1 = old[i+1], n2 = cur[i+2], o2 = old[i+2], n3 = cur[i+3], o3 = old[i+3];\n" ++
      s!"            const {ut} d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;\n" ++
      s!"            if (!(d0 | d1 | d2 | d3)) continue;\n" ++
      s!"            if (d0 && d1 && d2 && d3) \{\n" ++
      s!"                old[i] = n0; old[i+1] = n1; old[i+2] = n2; old[i+3] = n3;\n" ++
      s!"                const uint64_t a0 = glean_fold64(UINT64_C({key}), {off} + i * {sc}), a1 = glean_fold64(UINT64_C({key}), {off} + (i + 1) * {sc});\n" ++
      s!"                const uint64_t a2 = glean_fold64(UINT64_C({key}), {off} + (i + 2) * {sc}), a3 = glean_fold64(UINT64_C({key}), {off} + (i + 3) * {sc});\n" ++
      s!"                h0 ^= (glean_fold64(a0, o0) & (0 - (uint64_t)(o0 != 0))) ^ (glean_fold64(a0, n0) & (0 - (uint64_t)(n0 != 0)));\n" ++
      s!"                h1 ^= (glean_fold64(a1, o1) & (0 - (uint64_t)(o1 != 0))) ^ (glean_fold64(a1, n1) & (0 - (uint64_t)(n1 != 0)));\n" ++
      s!"                h2 ^= (glean_fold64(a2, o2) & (0 - (uint64_t)(o2 != 0))) ^ (glean_fold64(a2, n2) & (0 - (uint64_t)(n2 != 0)));\n" ++
      s!"                h3 ^= (glean_fold64(a3, o3) & (0 - (uint64_t)(o3 != 0))) ^ (glean_fold64(a3, n3) & (0 - (uint64_t)(n3 != 0)));\n" ++
      s!"            } else \{\n" ++
      s!"                if (d0) \{ old[i] = n0; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {sc}); h0 ^= (o0 ? glean_fold64(a, o0) : 0) ^ (n0 ? glean_fold64(a, n0) : 0); }\n" ++
      s!"                if (d1) \{ old[i+1] = n1; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (i + 1) * {sc}); h1 ^= (o1 ? glean_fold64(a, o1) : 0) ^ (n1 ? glean_fold64(a, n1) : 0); }\n" ++
      s!"                if (d2) \{ old[i+2] = n2; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (i + 2) * {sc}); h2 ^= (o2 ? glean_fold64(a, o2) : 0) ^ (n2 ? glean_fold64(a, n2) : 0); }\n" ++
      s!"                if (d3) \{ old[i+3] = n3; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (i + 3) * {sc}); h3 ^= (o3 ? glean_fold64(a, o3) : 0) ^ (n3 ? glean_fold64(a, n3) : 0); }\n" ++
      s!"            }\n" ++
      s!"        }\n" ++
      s!"        h ^= h0 ^ h1 ^ h2 ^ h3;\n" ++ tail ++
      s!"    }\n"
    else
      s!"    for (size_t i = 0; i < {cells}; i++) \{ uint{r.octets * 8}_t nv, ov; memcpy(&nv, p + {off} + i * {r.octets}, {r.octets}); memcpy(&ov, s + {off} + i * {r.octets}, {r.octets}); if (nv != ov) \{ memcpy(s + {off} + i * {r.octets}, &nv, {r.octets}); const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {r.octets}); h ^= (ov ? glean_fold64(a, ov) : 0) ^ (nv ? glean_fold64(a, nv) : 0); } }\n")
  s!"static {p.name} glean_w_{p.name};\nstatic {p.name} glean_sh_{p.name};\nstatic uint64_t glean_h_{p.name};\n" ++
  s!"static uint64_t glean_stand_{p.name}(void) \{\n" ++
  s!"    const unsigned char *p = (const unsigned char *)&glean_w_{p.name};\n" ++
  s!"    unsigned char *s = (unsigned char *)&glean_sh_{p.name};\n" ++
  s!"    uint64_t h = glean_h_{p.name};\n" ++ regLoops ++
  s!"    glean_h_{p.name} = h;\n    return h;\n}\n"

/-- Self-contained AOT C journey driver (`--journey-aot` / `--law --opt --journey-aot`):
    executes compiled C laws forward & backward directly with incremental shadow-diff
    `standing()`/`seen` verification at full native `-O3` speed (no external include needed for closed worlds). -/
def speakJourneyAot (worlds : List Place) (laws : List Law) (journeys : List Journey) : IO Unit := do
  for p in worlds do
    if let some m := p.wrong then throw (IO.userError m)
  for l in laws do
    if let some m := l.place.shut l.step l.named then throw (IO.userError m)
  if journeys.isEmpty then
    throw (IO.userError "there is no journey in it. a journey is written  journey name { law(numbers) ... }")
  let optMode := (← IO.getEnv "GLEAN_OPT").isSome
  let reaches := worlds.filter fun p => !p.nests.isEmpty
  let laid := worlds.filter fun p => p.regs.any (·.2 ≠ [])
  let top := "#pragma GCC diagnostic ignored \"-Wunused-function\"\n" ++ (if reaches.isEmpty then "" else "#define GLEAN_NEST_HERE\n#include \"nest.h\"\n")
  let said := String.join (worlds.map fun p => p.print optMode ++ (if p.nested then s!"_Static_assert(sizeof({p.name}) <= 4096, \"nested cursor exceeds 4096 bytes\");\n" else "")
    ++ String.join ((laws.filter (·.place.name == p.name)).map (Law.print · false optMode false)))
  let stands := String.join (laid.map aotStandWorld)
  let resetWorlds := String.join (laid.map fun p => s!"    memset(&glean_w_{p.name}, 0, sizeof glean_w_{p.name}); memset(&glean_sh_{p.name}, 0, sizeof glean_sh_{p.name}); glean_h_{p.name} = 0;\n")
  let zeroCheck := String.join (laid.map fun p =>
    s!"    \{ const unsigned char *q = (const unsigned char *)&glean_w_{p.name}; for (size_t i = 0; i < sizeof glean_w_{p.name}; i++) all_zero &= !q[i]; }\n")
  let standing := s!"static uint64_t glean_standing(void) \{ return {if reaches.isEmpty then "0" else "glean_nest_settle(glean_n)"}{String.join (laid.map fun p => s!" ^ glean_stand_{p.name}()")}; }\n"
  let cursorCode :=
    "#include <stdio.h>\n#include <string.h>\n" ++
    "static inline uint64_t glean_fold64(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }\n" ++
    "typedef struct { uint64_t root[1], clock[1], seen[1]; } glean_aot_cursor;\n" ++
    "static inline void glean_aot_step(glean_aot_cursor *w, int64_t delta) {\n" ++
    "    w->root[0] ^= (uint64_t)delta; w->clock[0] += 1u;\n" ++
    "    w->seen[0] += glean_fold64(glean_fold64(1u, w->root[0]), w->clock[0]);\n" ++
    "}\n" ++
    "static inline void glean_aot_step_back(glean_aot_cursor *w, int64_t delta) {\n" ++
    "    w->seen[0] -= glean_fold64(glean_fold64(1u, w->root[0]), w->clock[0]);\n" ++
    "    w->clock[0] -= 1u; w->root[0] ^= (uint64_t)delta;\n" ++
    "}\n"
  let goes := String.join (journeys.map fun j =>
    s!"static int glean_journey_{j.name}(void) \{\n" ++ resetWorlds ++
    (if reaches.isEmpty then "" else "    glean_n = glean_nest_new();\n" ++ String.join (reaches.map fun p => s!"    glean_nest_bind(&glean_w_{p.name}, glean_n);\n")) ++
    s!"    memset(&glean_m, 0, sizeof glean_m); glean_count = 0; glean_lost = 0;\n{jocs laws "    " false 0 j.steps}" ++
    s!"    const uint64_t seen = glean_m.seen[0], count = glean_count;\n{jocs laws "    " true 0 j.steps.reverse}" ++
    "    int all_zero = 1;\n" ++ zeroCheck ++
    s!"    const int ok = !glean_lost && !glean_m.root[0] && !glean_m.clock[0] && !glean_m.seen[0] && !glean_standing() && all_zero{if reaches.isEmpty then "" else " && !glean_nest_kept(glean_n)"};\n" ++
    (if reaches.isEmpty then "" else "    glean_nest_end(glean_n); glean_n = NULL;\n") ++
    s!"    printf(\"{j.name}: %llu instructions, seen %016llx, %s\\n\", (unsigned long long)count, (unsigned long long)seen, ok ? \"returned\" : \"LOST\");\n    return !ok;\n}\n")
  let dispatch := String.join (journeys.map fun j =>
    s!"    \{ int ask = argc <= 1; for (int i = 1; i < argc; i++) ask |= !strcmp(argv[i], \"{j.name}\"); if (ask) bad |= glean_journey_{j.name}(); }\n")
  let main := "int main(int argc, char **argv) {\n    int bad = 0;\n" ++ dispatch ++ "    return bad;\n}\n"
  let code := top ++ head ++ said ++ cursorCode ++ stands ++
    "static glean_aot_cursor glean_m; static uint64_t glean_count; static int glean_lost;\n" ++
    (if reaches.isEmpty then "" else "static glean_nest *glean_n;\n") ++ standing ++
    "static void glean_stepped(int back) {\n    const uint64_t delta = glean_standing() ^ glean_m.root[0];\n    if (back) glean_aot_step_back(&glean_m, (int64_t)delta); else { glean_aot_step(&glean_m, (int64_t)delta); glean_count++; }\n}\n" ++
    goes ++ main
  if let some outPath := (← IO.getEnv "GLEAN_OUT") then
    IO.FS.writeFile outPath code
  else
    IO.print code

end glean
