import Std

/-! The moving thresholds in LANDMARKS.md. Indices increase from a
leaf to the requested cell. Prices at inactive positions are unused. -/
namespace LinearMatroid.Landmarks

/-- Extrema on nested sets of marks. Apply to the ancestors and
descendants of a fixed position, with the respective sentinels. -/
theorem refine (old new : Nat → Prop) (incl : ∀ x, old x → new x)
    (a b c d : Nat) (lo : old a) (hi : old b)
    (lower : ∀ x, new x → c ≤ x) (upper : ∀ x, new x → x ≤ d) :
    c ≤ a ∧ b ≤ d :=
  ⟨lower a (incl a lo), upper b (incl b hi)⟩

/-- A marked node on the path separates the endpoint demands. -/
theorem separate (x a lo v hi b y : Nat)
    (hx : x ≤ a) (ha : a ≤ lo) (hl : lo ≤ v)
    (hr : v ≤ hi) (hb : hi ≤ b) (hy : b < y) :
    x ≤ lo ∧ lo ≤ hi ∧ hi < y := by omega

/-- First failure of a test along a finite walk. -/
theorem first (p : Nat → Prop) [DecidablePred p] (h : Nat)
    (start : p 0) (stop : ¬ p h) :
    ∃ i, i < h ∧ p i ∧ ¬ p (i+1) := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    by_cases e : p h
    · exact ⟨h,by omega,e,stop⟩
    obtain ⟨i,u,w,z⟩ := ih e
    exact ⟨i,by omega,w,z⟩

/-- Charge against the parent threshold, shared by all upper clients. -/
theorem up (r a : Nat → Nat) (h p : Nat) (start : r 0 ≤ a 0)
    (mono : ∀ i, i < h → a i ≤ a (i+1))
    (last : a h ≤ p) (bad : p < r h) :
    ∃ i, i < h ∧ r i ≤ a (i+1) ∧ a (i+1) < r (i+1) := by
  obtain ⟨i,e,f,g⟩ := first (fun j => r j ≤ a j) h start (by omega)
  exact ⟨i,e,Nat.le_trans f (mono i e),Nat.lt_of_not_ge g⟩

/-- Only the walk of this active high client needs monotonicity. -/
theorem down (r a : Nat → Nat) (h p : Nat) (start : a 0 < r 0)
    (mono : ∀ i, i < h → a (i+1) ≤ a i)
    (last : p ≤ a h) (bad : r h ≤ p) :
    ∃ i, i < h ∧ a (i+1) < r i ∧ r (i+1) ≤ a (i+1) := by
  obtain ⟨i,e,f,g⟩ := first (fun j => a j < r j) h start (by omega)
  exact ⟨i,e,Nat.lt_of_le_of_lt (mono i e) f,Nat.le_of_not_gt g⟩

/-- Packs are intervals in the sorted list of child representatives.
At most one output interval crosses a specified gap. -/
theorem uniquePack (lo hi : Nat → Nat)
    (ordered : ∀ i j, i < j → hi i ≤ lo j) (p i j : Nat)
    (ai : lo i ≤ p) (bi : p < hi i) (aj : lo j ≤ p) (bj : p < hi j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · have := ordered i j a
    omega
  · exact a
  · have := ordered j i a
    omega

end LinearMatroid.Landmarks
