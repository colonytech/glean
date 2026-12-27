namespace Glean.Quantum.TableName

abbrev Row := Fin 256
abbrev Lane := Fin 4
abbrev Directory := UInt64 → UInt64
def base (p r c : UInt64) := (((p <<< 16) ||| (r <<< 8)) ||| c) <<< 2
def atWord (p : UInt64) (r c : Row) (j : Lane) :=
  base p (UInt64.ofNat r.val) (UInt64.ofNat c.val) ||| UInt64.ofNat j.val

theorem name_collision :
    (0 : UInt64) ≠ 70368744177664 ∧ base 0 0 0 = base 70368744177664 0 0 := by decide

theorem temporary_collision : base 17592186044416 0 0 = 4611686018427387904 := by decide

theorem exact_word (p : UInt64) (r c : Row) (j : Lane) (hp : p.toNat < 2^46) :
    (atWord p r c j).toNat = p.toNat * 262144 + r.val * 1024 + c.val * 4 + j.val := by
  have h1 : (p <<< 16).toNat = p.toNat <<< 16 := by
    rw [UInt64.toNat_shiftLeft]
    change (p.toNat <<< 16) % 2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (UInt64.ofNat r.val <<< 8).toNat = r.val <<< 8 := by
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : r.val < 2^64)]
    change (r.val <<< 8) % 2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h3 : ((p <<< 16) ||| (UInt64.ofNat r.val <<< 8) ||| UInt64.ofNat c.val).toNat =
      p.toNat * 65536 + (r.val * 256 + c.val) := by
    rw [UInt64.toNat_or,UInt64.toNat_or,h1,h2,UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : c.val < 2^64), Nat.or_assoc,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : c.val < 2^8), Nat.shiftLeft_eq r.val,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega : r.val * 2^8 + c.val < 2^16), Nat.shiftLeft_eq]
  rw [atWord,base,UInt64.toNat_or,UInt64.toNat_shiftLeft,h3,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j.val < 2^64)]
  change (((p.toNat * 65536 + (r.val * 256 + c.val)) <<< 2) % 2^64 ||| j.val) = _
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : j.val < 2^2), Nat.shiftLeft_eq]
  omega

structure Valid (n : Nat) (m : Directory) : Prop where
  space : n < 2^46
  bounded : ∀ g, (m g).toNat ≤ n
  unique : ∀ g h, m g ≠ 0 → m g = m h → g = h

def empty : Directory := fun _ => 0

theorem initial : Valid 0 empty := by
  exact ⟨by decide, fun _ => Nat.le_refl _, fun _ _ h => False.elim (h rfl)⟩

def assign (m : Directory) (g : UInt64) (p : UInt64) : Directory :=
  fun h => if h = g then m h + p else m h

def release (m : Directory) (g : UInt64) (p : UInt64) : Directory :=
  fun h => if h = g then m h - p else m h

theorem last_out (m : Directory) (g p : UInt64) : release (assign m g p) g p = m := by
  funext h
  by_cases eq : h = g <;> simp [release,assign,eq]

theorem fresh {n : Nat} {m : Directory} (ok : Valid n m) (g : UInt64)
    (absent : m g = 0) (room : n + 1 < 2^46) :
    Valid (n+1) (assign m g (UInt64.ofNat (n+1))) := by
  have fits : (UInt64.ofNat (n+1)).toNat = n+1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hit : assign m g (UInt64.ofNat (n+1)) g = UInt64.ofNat (n+1) := by
    simp only [assign,ite_true,absent,UInt64.zero_add]
  have miss (x) (hx : x ≠ g) : assign m g (UInt64.ofNat (n+1)) x = m x := by
    simp only [assign,ite_eq_right hx]
  refine ⟨room, ?_, ?_⟩
  · intro x
    by_cases h : x = g
    · rw [h,hit,fits]
      exact Nat.le_refl _
    · simp only [assign,ite_eq_right h]
      exact Nat.le.step (ok.bounded x)
  · intro x y live same
    by_cases hx : x = g <;> by_cases hy : y = g
    · exact hx.trans hy.symm
    · rw [hx,hit,miss y hy] at same
      have e := congrArg UInt64.toNat same
      have := ok.bounded y
      omega
    · rw [hy,hit,miss x hx] at same
      have e := congrArg UInt64.toNat same
      have := ok.bounded x
      omega
    · simp [assign,hx,hy] at same live
      exact ok.unique x y live same

theorem disjoint {n : Nat} {m : Directory} (ok : Valid n m)
    (g h : UInt64) (r c r' c' : Row) (j j' : Lane)
    (live : m g ≠ 0) (eq : atWord (m g) r c j = atWord (m h) r' c' j') :
    g = h ∧ r = r' ∧ c = c' ∧ j = j' := by
  have e := congrArg UInt64.toNat eq
  rw [exact_word _ _ _ _ (Nat.lt_of_le_of_lt (ok.bounded g) ok.space),
      exact_word _ _ _ _ (Nat.lt_of_le_of_lt (ok.bounded h) ok.space)] at e
  have hp : (m g).toNat = (m h).toNat := by omega
  have hr : r.val = r'.val := by omega
  have hc : c.val = c'.val := by omega
  exact ⟨ok.unique g h live (UInt64.toNat_inj.mp hp),Fin.ext hr,Fin.ext hc,Fin.ext (by omega)⟩

theorem temporary {n : Nat} {m : Directory} (ok : Valid n m) (g : UInt64) (r c : Row)
    (j : Lane) (live : m g ≠ 0) : 3 < (atWord (m g) r c j).toNat := by
  rw [exact_word _ _ _ _ (Nat.lt_of_le_of_lt (ok.bounded g) ok.space)]
  have h : (m g).toNat ≠ 0 := fun hz => live (UInt64.toNat_inj.mp hz)
  omega

#print axioms name_collision
#print axioms temporary_collision
#print axioms exact_word
#print axioms initial
#print axioms last_out
#print axioms fresh
#print axioms disjoint
#print axioms temporary
end Glean.Quantum.TableName
