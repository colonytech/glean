import Lean

/-!
Extract the declaration, statement, expression and journey syntax at the token
boundary. Keep a separate variable for each binding power. A compound terminal
has a short production whose left side is its sequence of reader positions.
-/
namespace production

structure Rule where
  lhs : List String
  rhs : List String
  line : Nat
  deriving Inhabited

structure Table where
  rules : Array Rule := #[]
  fresh : Nat := 0
  line : Nat := 0
  tokens : List String := []

abbrev Build := StateT Table (Except String)

def add (name : String) (body : List String) : Build Unit := do
  modify fun t => {t with rules := t.rules.push ⟨[name], body, t.line⟩}

def variableName : Build String := do
  let n := (← get).fresh
  modify fun t => {t with fresh := n + 1}
  return "group" ++ toString n

def mapped (x : String) : Build String := do
  if x.startsWith "#" then return x
  if ["ident","num","str","docComment"].contains x then return "#" ++ x
  if ["command","gsize","gclock","greg","gtable","glook","gfn","gty","gjo","gst","gex"].contains x ||
      (x.startsWith "gex:" && (x.drop 4).toString.toNat?.isSome) then return x
  throw ("unknown parser atom " ++ x)

def modifyAtom (x : String) (op : String) : Build String := do
  let v ← variableName
  match op with
  | "?" => add v []; add v [x]
  | "*" => add v []; add v [x,v]
  | ",*" | ",+" =>
    if op == ",*" then add v []
    let tailName ← variableName
    add v [x,tailName]
    add tailName []
    add tailName ["#,",x,tailName]
  | _ => throw ("unknown repetition " ++ op)
  return v

def tokenize (input : String) : Except String (List String) := do
  let pieces := input.splitOn "\""
  if pieces.length % 2 != 1 then throw "unmatched literal"
  let mut result := #[]
  for piece in pieces, i in [:pieces.length] do
    if i % 2 == 1 then
      let token := piece.trimAscii.toString
      if token.isEmpty then throw "empty literal"
      result := result.push ("#" ++ token)
    else
      let mut line := piece.replace "&" " "
      for mark in ["(",")","?","*","+"] do
        line := line.replace mark (" " ++ mark ++ " ")
      line := ((line.replace "," " , ").replace " ,  *" " ,*").replace " ,  +" " ,+"
      for token in line.splitOn " " do
        if !["","noWs","ppLine","colGt","atomic"].contains token then result := result.push token
  return result.toList

def sequence : Nat → Bool → Build (List String)
  | 0, _ => throw "syntax nesting exceeded the number of input tokens"
  | fuel+1, nested => do
    let x :: rest := (← get).tokens | do
      if nested then throw "missing closing group"
      return []
    modify fun t => {t with tokens := rest}
    if x == ")" then
      if !nested then throw "extra closing group"
      return []
    let mut atom := ""
    if x == "(" then
      let body ← sequence fuel true
      if body.isEmpty then throw "empty syntax group"
      atom ← variableName
      add atom body
    else atom ← mapped x
    if let op :: more := (← get).tokens then
      if ["?","*",",*",",+"].contains op then
        modify fun t => {t with tokens := more}
        atom ← modifyAtom atom op
    return atom :: (← sequence fuel nested)

def extract (lines : List String) : Build Nat := do
  add "program" []
  add "program" ["command","program"]
  let mut count := 0
  let mut powers : List Nat := [0]
  let mut alternatives : Array (Nat × List String × Nat) := #[]
  for line in lines, i in [:lines.length] do
    if !(line.startsWith "syntax " || line.startsWith "syntax:") then continue
    if line.endsWith " : term" || line.startsWith "syntax \"glean_last% " then continue
    let tag := (line.splitOn " ").headD ""
    let raw := (line.drop (tag.length + 1)).toString
    let (sym, text) ← match raw.splitOn " := " with
      | [sym,text] => pure (sym,text)
      | [_] => match raw.splitOn " : " with
        | [] | [_] => throw ("missing category " ++ raw)
        | parts => pure (parts.getLast!, String.intercalate " : " parts.dropLast)
      | _ => throw ("ambiguous definition " ++ raw)
    let tokens ← ofExcept (tokenize text)
    modify fun t => {t with line := i+1, tokens}
    let xs ← sequence (tokens.length + 1) false
    if xs.isEmpty || !(← get).tokens.isEmpty then throw ("unread declaration " ++ line)
    if sym == "gex" then
      let power ← if tag == "syntax" then pure 1024 else
        match (tag.drop 7).toString.toNat? with
        | some p => pure p
        | none => throw ("unknown binding power " ++ tag)
      alternatives := alternatives.push (power,xs,i+1)
    else add sym xs
    for x in tokens do
      if x.startsWith "gex:" then powers := (x.drop 4).toString.toNat! :: powers
    count := count + 1
  for p in powers.eraseDups do
    for (level,xs,line) in alternatives do
      if level >= p then
        modify fun t => {t with line}
        add (if p == 0 then "gex" else "gex:" ++ toString p) xs
  return count

def compound (s : String) : Bool :=
  s.startsWith "#" && s.length > 2 && (s.drop 1).toString.toList.all (fun c => !c.isAlphanum)

def positions (token : String) : List String :=
  (List.range (token.length - 1)).map fun i => "byte" ++ toString i ++ token

def expand (s : String) : List String := if compound s then positions s else [s]

def number (vars terms : List String) (x : String) : Int :=
  if x.startsWith "#" then -Int.ofNat (terms.idxOf x + 1) else Int.ofNat (vars.idxOf x + 1)

def run (file out : String) : IO Unit := do
  let proof ← IO.Process.output {cmd := "lean", args := #["-DwarningAsError=true","lang/preservation.lean"]}
  if proof.exitCode != 0 || !proof.stdout.contains "'Glean.Grammar.language'" ||
      proof.stdout.contains "sorryAx" then
    throw (IO.userError ("token-language preservation failed\n" ++ proof.stdout ++ proof.stderr))
  IO.FS.writeFile (out ++ "/preservation.log") proof.stdout
  let text ← IO.FS.readFile file
  let (declarations,t) ← match (extract (text.splitOn "\n")).run {} with
    | .ok result => pure result
    | .error msg => throw (IO.userError msg)
  let tokens := ((t.rules.toList.flatMap (·.rhs)).filter (·.startsWith "#")).eraseDups
  let joined := tokens.filter compound
  let base := t.rules.toList.map fun r => {r with rhs := r.rhs.flatMap expand}
  let rules := base ++ joined.map (fun x => Rule.mk (positions x) [x] 0)
  let vars := (rules.flatMap (·.lhs)).eraseDups
  let idOf := number vars tokens
  if declarations == 0 || joined.isEmpty || vars.head? != some "program" then
    throw (IO.userError "missing program or scanner")
  -- Give descent witnesses for the live grammar to check independently.
  let mut reaches := #[("program",1)]
  let mut heights : Array (String × Nat) := #[]
  let lookup := fun (xs : Array (String × Nat)) (v : String) =>
    ((xs.find? (fun p => p.1 == v)).map Prod.snd).getD 0
  for level in [1:vars.length+1] do
    let before := (reaches.size,heights.size)
    for r in rules do
      if r.lhs.all (fun v => lookup reaches v > 0 && lookup reaches v <= level) then
        for v in r.rhs do
          if !v.startsWith "#" && lookup reaches v == 0 then reaches := reaches.push (v,level+1)
      if r.rhs.all (fun v => v.startsWith "#" || (lookup heights v > 0 && lookup heights v < level)) then
        for v in r.lhs do
          if lookup heights v == 0 then heights := heights.push (v,level)
    if before == (reaches.size,heights.size) then break
  if reaches.size != vars.length || heights.size != vars.length then
    throw (IO.userError "a production is disconnected or unproductive")
  let mut script := "\njourney certify_unrestricted {\n"
  for v in vars do
    script := script ++ s!"  height({idOf v},{lookup reaches v},{lookup heights v})\n"
  let mut listing := ""
  for r in rules, i in [:rules.length] do
    let symbols := r.lhs ++ r.rhs
    if r.lhs.length == 1 && (r.lhs.head!.startsWith "byte" || r.lhs.head!.startsWith "#") then
      throw (IO.userError "category name overlaps reader alphabet")
    for x in symbols do
      if !(vars.contains x || tokens.contains x) then throw (IO.userError ("undefined " ++ x))
    let bodyText := if r.rhs.isEmpty then "ε" else String.intercalate " " r.rhs
    listing := listing ++ s!"{i}  {r.line}  {String.intercalate " " r.lhs} -> {bodyText}\n"
    script := script ++ s!"  production({i},{r.lhs.length},{r.rhs.length})\n"
    for x in symbols, j in [:symbols.length] do
      script := script ++ s!"  letter({i},{j},{idOf x})\n"
  script := script ++ s!"  round \{ certify_rules({rules.length},{vars.length},{tokens.length},1,{joined.length}) }\n"
  for op in joined, i in [:joined.length] do
    let bytes := (op.drop 1).toString.toList.map Char.toNat
    if bytes.length != 2 && bytes.length != 3 then throw (IO.userError ("unknown operator " ++ op))
    let a := bytes[0]!
    let b := bytes[1]!
    let c := bytes[2]?.getD 0
    let idx := base.length+i
    script := script ++ s!"  round \{ spelling({idx},{idOf op},{a},{b},{c}) }\n"
  script := script ++ "}\n"
  let raw ← IO.FS.readFile "standalone/source/core/12-reader.glean"
  let [_,afterName] := raw.splitOn "part rdscan of native {" | throw (IO.userError "missing reader")
  let [body,_] := afterName.splitOn "\n}\n\n-- the compiler groups" | throw (IO.userError "unknown reader")
  let bridge ← IO.FS.readFile "lang/spelling.glean"
  IO.FS.writeFile (out ++ "/rules.glean") ("\npart rdscan of grammar {" ++ body ++ "\n}\n" ++ bridge ++ script)
  IO.FS.writeFile (out ++ "/productions.txt") listing
  IO.println s!"{declarations} syntax declarations, {rules.length} productions, {vars.length} variables, {tokens.length} terminals, {joined.length} compound tokens"
end production

def main (args : List String) : IO Unit := do
  let [src,dir] := args | throw (IO.userError "usage: production source directory")
  production.run src dir
