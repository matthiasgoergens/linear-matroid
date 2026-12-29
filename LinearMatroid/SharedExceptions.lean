import LinearMatroid.PublicBuckets

namespace LinearMatroid.SharedExceptions
open Classical InversionMatch
noncomputable section
variable {α : Type}

/-- A split may use any submatching of a transitive relation.
All transfers in the run must admit one common cover. -/
structure Cover (α : Type) where
  edge : α → α → Prop
  bad : α → Prop
  chain : ∀ {x y z}, edge x y → edge y z → edge x z
  hits : ∀ {x y}, edge x y → ¬bad x → bad y

def bins (p : Order α) (b : α → Nat) (bad : α → Prop)
    (agree : ∀ x y, ¬bad x → ¬bad y → p.pos x < p.pos y → b x ≤ b y) :
    Cover α where
  edge x y := p.pos x < p.pos y ∧ b y < b x
  bad := bad
  chain u v := ⟨Nat.lt_trans u.1 v.1,Nat.lt_trans v.2 u.2⟩
  hits := by
    intro x y h hx
    exact byContradiction fun hy => Nat.not_le_of_gt h.2 (agree x y hx hy h.1)

theorem transfer {p q : Order α} {M : Rank α} (b : α → Nat) (bad : α → Prop)
    (agree : ∀ x y, ¬bad x → ¬bad y → p.pos x < p.pos y → b x ≤ b y)
    (x y : α)
    (stable : b x ≤ b y → p.pos x < p.pos y → q.pos x < q.pos y)
    (pair : paired M p q x y) : (bins p b bad agree).edge x y := by
  obtain ⟨f,r⟩ := inversion pair
  exact ⟨f,Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge (Nat.le_of_lt (stable h f)) r⟩

variable (c : Cover α)

def sends (x : α) := ∃ y, c.edge x y ∧ ¬c.bad y

def coin (x : α) (bit : Bool) : Nat :=
  if c.bad x then if sends c x then bit.toNat else (!bit).toNat else 0

def good (x : α) : Nat := if c.bad x then 0 else 1

theorem unit (x : α) (v : Bool) :
    coin c x v + good c x ≤ 1 := by
  unfold coin good
  cases v <;> split <;> simp <;> split <;> simp

theorem debit {x y : α} (h : c.edge x y) :
    coin c x false + coin c y true + good c x + good c y ≤
    coin c x true + coin c y false := by
  have h1 : ¬c.bad y → sends c x := fun u => ⟨y,h,u⟩
  have h2 : sends c y → sends c x := by
    rintro ⟨z,f,u⟩
    exact ⟨z,c.chain h f,u⟩
  have h3 (z : α) : sends c z → c.bad z := by
    rintro ⟨w,f,u⟩
    exact byContradiction fun hz => u (c.hits f hz)
  have := c.hits h
  have := h3 x
  have := h3 y
  unfold coin good
  simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true]
  grind

abbrev State (α : Type) := List (α × Bool)

def bank (s : State α) := (s.map (fun t => coin c t.1 t.2)).sum
def size (s : State α) := (s.map (fun t => if c.bad t.1 then 1 else 0)).sum

/-- Serialise disjoint matched exchanges. Retiring a fixed label is free.
An arbitrary live flip is a spill. Count good changes from both sources. -/
inductive Run : State α → Nat → Nat → State α → Prop where
  | stop (s) : Run s 0 0 s
  | perm {s t u j k} (p : s.Perm t) (r : Run t j k u) : Run s j k u
  | retire {s u j k} (x : α × Bool) (r : Run s j k u) : Run (x::s) j k u
  | spill {s u j k} (x : α) (v : Bool) (r : Run ((x,!v)::s) j k u) :
      Run ((x,v)::s) (j+good c x) (k+1) u
  | swap {s u j k x y} (h : c.edge x y) (r : Run ((x,false)::(y,true)::s) j k u) :
      Run ((x,true)::(y,false)::s) (j+good c x+good c y) k u

theorem telescope {s u : State α} {j k : Nat} (r : Run c s j k u) :
    bank c u + j ≤ bank c s + k := by
  induction r with
  | stop => simp
  | perm p _ ih =>
    unfold bank at *
    have same {a b : List Nat} (e : a.Perm b) : a.sum = b.sum := by
      induction e with
      | nil => rfl
      | cons _ _ f => simp [f]
      | swap => simp only [List.sum_cons]; omega
      | trans _ _ f g => exact f.trans g
    rw [same (p.map _)]
    exact ih
  | retire _ _ ih =>
    simp only [bank,List.map_cons,List.sum_cons] at *
    omega
  | spill x v _ ih =>
    have := unit c x (!v)
    simp only [bank,List.map_cons,List.sum_cons] at *
    omega
  | swap h _ ih =>
    have := debit c h
    simp only [bank,List.map_cons,List.sum_cons] at *
    omega

theorem bound {s u : State α} {j k : Nat} (r : Run c s j k u) :
    j ≤ size c s + k := by
  have h (l : State α) : bank c l ≤ size c l := by
    induction l with
    | nil => simp [bank,size]
    | cons x l ih =>
      have := unit c x.1 x.2
      simp only [bank,size,List.map_cons,List.sum_cons,good] at *
      by_cases hb : c.bad x.1 <;> simp [hb] at * <;> omega
  have := telescope c r
  have := h s
  omega

theorem cleanup (q cost wrong holes prep : Rat)
    (positive : 12*cost + 48*wrong ≤ q + prep)
    (charge : 1735*q ≤ 10000*(cost+prep) + 20010*(2*holes + 2*wrong))
    (nn : 0 ≤ cost ∧ 0 ≤ wrong ∧ 0 ≤ holes ∧ 0 ≤ prep) :
    q + cost + wrong ≤ 64*(holes+prep) := by grind

end
end LinearMatroid.SharedExceptions
