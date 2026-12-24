import Std

/-! Local prefix identities for a quota-aligned release tree. -/
namespace LinearMatroid.ReleaseTree
variable {α : Type}

/-- Projecting a prefix of a merge to one child gives a prefix
of that child. The retained count determines the exact prefix. -/
theorem project (xs : List α) (p : α → Bool) (k : Nat) :
    (xs.take k).filter p = (xs.filter p).take ((xs.take k).filter p).length := by
  induction xs generalizing k with
  | nil => simp
  | cons a xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      cases h : p a <;> simp [h,← ih k]

/-- If the global list stops at g and the local query at k, only
the intervening band changes. -/
theorem repair (xs : List α) (g k : Nat) :
    (k ≤ g → xs.take g = xs.take k ++ (xs.drop k).take (g-k)) ∧
    (g ≤ k → xs.take k = xs.take g ++ (xs.drop g).take (k-g)) := by
  constructor <;> intro h <;> rw [← List.take_add, Nat.add_sub_of_le h]

/-- A strict ancestor leaves at least the starting local count k
after charging the frozen labels outside. -/
theorem capacity (k outside cap : Nat) (ok : k + outside ≤ cap) :
    k ≤ cap - outside := by omega

/-- If an omitted tail is nonempty, its last stored predecessor
witnesses every possible intrusion into a requested prefix. -/
theorem sentinel (w : α → Nat) (last hidden boundary : α)
    (ordered : w last < w hidden) (safe : w boundary < w last) :
    w boundary < w hidden := Nat.lt_trans safe ordered

/-- At a half split a child cap of at least 9/16 the parent cap
leaves a gap from the mean of at least h/16. -/
theorem slack (h c hits : Nat) (room : 9*h ≤ 16*c) (trigger : c ≤ hits) :
    8*h+h ≤ 16*hits := by omega

end LinearMatroid.ReleaseTree
