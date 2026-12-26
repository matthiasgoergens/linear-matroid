import Std

/-! Random greedy independent sets on graphs hidden by comparisons. -/
namespace LinearMatroid.PivotCover
open Classical
noncomputable section
variable {α : Type} (adj : α → α → Prop)

def step (s : α → Prop) (x : α) : α → Prop :=
  fun y => s y ∧ y ≠ x ∧ ¬ (s x ∧ adj x y)

def live (s : α → Prop) (xs : List α) := xs.foldl (step adj) s

theorem shrink (s : α → Prop) (xs : List α) (y : α) :
    live adj s xs y → s y := by
  induction xs generalizing s with
  | nil => exact id
  | cons x xs ih => exact fun h => (ih (step adj s x) h).1

def kept (s : α → Prop) : List α → List α
  | [] => []
  | x :: xs =>
    let t := kept (step adj s x) xs
    if s x then x :: t else t

theorem batch (s : α → Prop) (xs : List α) (y : α) (hy : y ∉ xs) :
    live adj s xs y ↔ s y ∧ ∀ x ∈ kept adj s xs, ¬ adj x y := by
  induction xs generalizing s with
  | nil => simp [live,kept]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at hy
    change live adj (step adj s x) xs y ↔ _
    rw [ih _ hy.2, kept]
    by_cases e : s x <;> simp [e,step,hy.1] <;> grind

theorem split (s : α → Prop) (a b : List α) :
    kept adj s (a ++ b) = kept adj s a ++ kept adj (live adj s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih =>
    simp only [List.cons_append,kept,ih]
    by_cases e : s x <;> simp [e,live]

theorem eligible (s : α → Prop) (xs : List α) (x : α)
    (h : x ∈ kept adj s xs) : s x := by
  induction xs generalizing s with
  | nil => simp [kept] at h
  | cons y ys ih =>
    rw [kept] at h
    split at h
    · rcases List.mem_cons.mp h with rfl|m
      · assumption
      · exact (ih _ m).1
    · exact (ih _ h).1

theorem independent (sym : ∀ x y, adj x y → adj y x) (irr : ∀ x, ¬ adj x x)
    (s : α → Prop) (xs : List α) (x y : α)
    (hx : x ∈ kept adj s xs) (hy : y ∈ kept adj s xs) : ¬ adj x y := by
  induction xs generalizing s with
  | nil => simp [kept] at hx
  | cons z zs ih =>
    by_cases e : s z
    · simp only [kept,ite_eq_left e,List.mem_cons] at hx hy
      rcases hx with rfl|a <;> rcases hy with rfl|b
      · exact irr _
      · exact fun h => (eligible adj _ _ _ b).2.2 ⟨e,h⟩
      · exact fun h => (eligible adj _ _ _ a).2.2 ⟨e,sym _ _ h⟩
      · exact ih _ a b
    · simp only [kept,ite_eq_right e] at hx hy
      exact ih _ hx hy

/-- Fix the order of all other vertices. Insert the earlier endpoint
after i others. The earlier endpoint kills the later one exactly if
both are live just before insertion. -/
def ready (s : α → Prop) (others : List α) (x y : α) (i : Nat) :=
  live adj s (others.take i) x ∧ live adj s (others.take i) y

theorem symmetry (s : α → Prop) (others : List α) (x y : α) (i : Nat) :
    ready adj s others x y i ↔ ready adj s others y x i := and_comm

theorem earlier (s : α → Prop) (others : List α) (x y : α) {i h : Nat}
    (le : i ≤ h) (ok : ready adj s others x y h) : ready adj s others x y i := by
  have one (z : α) (a : live adj s (others.take h) z) :
      live adj s (others.take i) z := by
    rw [← List.take_append_drop i (others.take h), List.take_take, Nat.min_eq_left le] at a
    unfold live at a
    rw [List.foldl_append] at a
    exact shrink adj _ _ _ a
  exact ⟨one _ ok.1,one _ ok.2⟩

/-- For each possible number i of preceding other vertices, there
are n-1-i choices of the later position. Count only one orientation. -/
def hits (s : α → Prop) (others : List α) (x y : α) (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => hits s others x y n i +
      if ready adj s others x y i then n-1-i else 0

theorem equalHits (s : α → Prop) (others : List α) (x y : α) (n h : Nat) :
    hits adj s others x y n h = hits adj s others y x n h := by
  induction h with
  | zero => rfl
  | succ i ih => rw [hits,hits,ih,symmetry adj s others x y]

def residual (s : α → Prop) (others : List α) (x y : α) (n h : Nat) :=
  if ready adj s others x y h then (n-h)*(n-h-1) else 0

theorem half (s : α → Prop) (others : List α) (x y : α) (n : Nat) :
    residual adj s others x y n (n/2) ≤ hits adj s others x y n (n/2) := by
  unfold residual
  split
  · rename_i ok
    have lower (i : Nat) (hi : i ≤ n/2) :
        (n-n/2)*i ≤ hits adj s others x y n i := by
      induction i with
      | zero => simp
      | succ i ih =>
        specialize ih (by omega)
        have r := earlier adj s others x y (i := i) (by omega) ok
        rw [hits,ite_eq_left r,Nat.mul_succ]
        omega
    exact Nat.le_trans (Nat.mul_le_mul_left (n-n/2) (show n-n/2-1 ≤ n/2 by omega)) (lower _ (Nat.le_refl _))
  · exact Nat.zero_le _

/-- On a fixed scan each removed vertex has just one killing pivot. -/
def kills (s : α → Prop) (x y : α) : List α → Prop
  | [] => False
  | z :: zs => (z = x ∧ s x ∧ s y ∧ adj x y) ∨ kills (step adj s z) x y zs

theorem alive (s : α → Prop) (x y : α) (xs : List α) (a : kills adj s x y xs) :
    s x ∧ s y := by
  induction xs generalizing s with
  | nil => contradiction
  | cons z zs ih =>
    rcases a with k|k
    · exact ⟨k.2.1,k.2.2.1⟩
    · exact ⟨(ih _ k).1.1,(ih _ k).2.1⟩

theorem unique (s : α → Prop) (x w y : α) (xs : List α)
    (a : kills adj s x y xs) (b : kills adj s w y xs) : x = w := by
  induction xs generalizing s with
  | nil => contradiction
  | cons z zs ih =>
    rcases a with k|k <;> rcases b with j|j
    · exact k.1.symm.trans j.1
    · exact False.elim ((alive adj _ _ _ _ j).2.2.2 (k.1.symm ▸ ⟨k.2.1,k.2.2.2⟩))
    · exact False.elim ((alive adj _ _ _ _ k).2.2.2 (j.1.symm ▸ ⟨j.2.1,j.2.2.2⟩))
    · exact ih _ k j

theorem removed (s : α → Prop) (y : α) (xs : List α) (sy : s y)
    (m : y ∈ xs) (out : y ∉ kept adj s xs) : ∃ x, kills adj s x y xs := by
  induction xs generalizing s with
  | nil => contradiction
  | cons z zs ih =>
    have ne : y ≠ z := by
      intro e
      subst z
      simp [kept,sy] at out
    by_cases h : s z ∧ adj z y
    · exact ⟨z,Or.inl ⟨rfl,h.1,sy,h.2⟩⟩
    obtain ⟨x,k⟩ := ih (step adj s z) ⟨sy,ne,h⟩ ((List.mem_cons.mp m).resolve_left ne)
      (by rw [kept] at out; split at out <;> simp_all)
    exact ⟨x,Or.inr k⟩

end
end LinearMatroid.PivotCover
