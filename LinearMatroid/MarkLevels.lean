import LinearMatroid.ConeDeletion

/-! Compress a menu by retaining the largest gate in each random filter.
A mark removes one endpoint's remaining obligations across all lower levels. -/
namespace LinearMatroid.MarkLevels
open Classical
noncomputable section
variable {V C : Type}

/-- True means dearer than the fixed target. Each obligation for a cheaper
forbidden y must have been paid for, or still lies below the current level. -/
def Safe (cheap gone : V → Prop) (forbid : V → Prop)
    (piece : Nat → V → V → Prop) (s : List V) (n : Nat) :=
  ∀ y, cheap y → forbid y → gone y ∨ ∃ z ∈ s, ∃ j < n, piece j z y

def rest (s : List V) (mark : V → Prop) := s.filter fun z => decide (¬mark z)

def erase (piece : Nat → V → V → Prop) (mark : V → Prop) (n : Nat) (y : V) :=
  ∃ z, mark z ∧ ∃ j < n, piece j z y

/-- Passing the folded gate rules out a cheap member at the current level.
Marked endpoints pay for all lower levels at once. -/
theorem descend {cheap gone forbid : V → Prop} {piece : Nat → V → V → Prop}
    {s : List V} {i : Nat} (mark : V → Prop)
    (old : Safe cheap gone forbid piece s (i+1))
    (fold : ∀ z ∈ rest s mark, ∀ y, piece i z y → ¬cheap y) :
    Safe cheap (fun y => gone y ∨ erase piece mark (i+1) y)
      forbid piece (rest s mark) i := by
  intro y c f
  obtain g|⟨z,a,j,b,p⟩ := old y c f
  · exact Or.inl (Or.inl g)
  by_cases m : mark z
  · exact Or.inl (Or.inr ⟨z,m,j,b,p⟩)
  have r : z ∈ rest s mark := List.mem_filter.mpr ⟨a,decide_eq_true m⟩
  have ne : j ≠ i := fun e => fold z r y (e ▸ p) c
  exact Or.inr ⟨z,r,j,by omega,p⟩

theorem promote (M : Rank V) (x : V) (prior : List V)
    (gone forbid : V → Prop) (piece : Nat → V → V → Prop) (s : List V)
    (live : ¬gone x) (safe : Safe (fun y => y ∈ prior) gone forbid piece s 0)
    (sound : M.r (fun y => ¬forbid y) < M.r (add x (fun y => ¬forbid y))) :
    takeItem M (fun y => ¬gone y) x prior := by
  apply ConeDeletion.promote M _ forbid x prior live _ sound
  intro y a f
  exact fun h => (safe y a f).elim h (by rintro ⟨_,_,j,b,_⟩; omega)

def failed (bad : V → Prop) (s : List V) := s.filter fun z => decide (bad z)

/-- A filter admits a passing witness and excludes all previously used failures.
Any best-gate representative in that filter supplies another disjoint trial. -/
theorem fresh (gate : C → Prop) (tail : C → List V) (bad keep : V → Prop)
    (w c : C) (used : List V)
    (hit : ∀ z ∈ tail w, keep z) (avoid : ∀ z ∈ used, ¬keep z)
    (best : (∀ z ∈ tail w, keep z) → gate w → gate c)
    (admit : ∀ z ∈ tail c, keep z) (pass : gate w) :
    gate c ∧ ∀ z ∈ failed bad (tail c), z ∉ used := by
  exact ⟨best hit pass,fun z a b => avoid z b (admit z (List.mem_filter.mp a).1)⟩

/-- The conditions on the filter prescribe compatible bits. -/
theorem compatible (bad : V → Prop) (w used : List V)
    (pass : ∀ z ∈ w, ¬bad z) (prior : ∀ z ∈ used, bad z) :
    ∀ z ∈ w, z ∉ used := fun z a b => pass z a (prior z b)

/-- An entire failed set marked makes the remaining literals true,
and their current images also pass. -/
theorem rescue (bad mark imagePass : V → Prop) (s : List V)
    (up : ∀ z ∈ s, ¬bad z → imagePass z)
    (hit : ∀ z ∈ failed bad s, mark z) :
    ∀ z ∈ rest s mark, ¬bad z ∧ imagePass z := by
  intro z a
  obtain ⟨m,r⟩ := List.mem_filter.mp a
  have h : ¬bad z := fun b => of_decide_eq_true r
    (hit z (List.mem_filter.mpr ⟨m,decide_eq_true b⟩))
  exact ⟨h,up z m h⟩

end
end LinearMatroid.MarkLevels
