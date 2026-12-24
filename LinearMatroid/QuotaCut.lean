import Std

/-! Local criterion for a lower-cap branch in laminar projection search. -/
namespace LinearMatroid.QuotaCut

/-- The path from a queried label to the root. Other counts include the
direct labels except the query and the capped counts of sibling subtrees. -/
structure Step where
  other : Nat
  cap : Nat

def scan : List Step → Nat → Nat
  | [], a => a
  | s::p, a => scan p (min s.cap (s.other + a))

/-- A strict overflow somewhere along the path with the query present. -/
def spills : List Step → Nat → Prop
  | [], _ => False
  | s::p, a => s.cap < s.other + a ∨ spills p (min s.cap (s.other + a))

theorem criterion (p : List Step) (a : Nat) :
    scan p (a+1) = scan p a ↔ spills p (a+1) := by
  induction p generalizing a with
  | nil => simp [scan,spills]
  | cons s p ih =>
    rw [scan,scan,spills]
    by_cases h : s.cap < s.other + (a+1)
    · rw [Nat.min_eq_left (by omega : s.cap ≤ s.other + (a+1)),
          Nat.min_eq_left (by omega : s.cap ≤ s.other + a)]
      simp [h]
    · rw [Nat.min_eq_right (by omega : s.other + (a+1) ≤ s.cap),
          Nat.min_eq_right (by omega : s.other + a ≤ s.cap)]
      simpa [h,Nat.add_assoc] using ih (s.other + a)

/-- If a safe descendant spills, at some path index its cap must lie
strictly below the current inflow. -/
theorem cut {ι : Type} (path : List ι) (flow cap smallerFlow smallerCap : ι → Nat)
    (fail : ∀ i ∈ path, flow i ≤ cap i)
    (mono : ∀ i ∈ path, smallerFlow i ≤ flow i)
    (ok : ∃ i ∈ path, smallerCap i < smallerFlow i) :
    ∃ i ∈ path, smallerCap i < flow i ∧ smallerCap i < cap i := by
  obtain ⟨i,m,h⟩ := ok
  have := fail i m
  have := mono i m
  exact ⟨i,m,by omega,by omega⟩

end LinearMatroid.QuotaCut
