import LinearMatroid.DotLayers

/-! Charge many different loss and win certificates in a single scan. -/
namespace LinearMatroid.ConflictScan
open Freeze DotLayers
variable {α : Type}

/-- L must precede x, F must follow it. Later requirements must
not prohibit anything already used in an earlier test. -/
def compatible (L F : α → Mask α) (x y : α) :=
  ∀ z, add x (L x) z → ¬add y (F y) z

def clean (L F : α → Mask α) (x : α) :=
  ∀ z, L x z → ¬add x (F x) z

theorem bound (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (I J U : Mask α) (L F : α → Mask α) (l : List α)
    (inside : ∀ x ∈ l, Sub (add x (L x)) U)
    (loss : ∀ x ∈ l, M.r (add x (join (L x) I)) ≤ M.r (join (L x) I))
    (gain : ∀ x ∈ l, let H := fun z => U z ∧ ¬add x (F x) z;
                      M.r (join H J) < M.r (add x (join H J)))
    (ok : ∀ x ∈ l, clean L F x)
    (order : l.Pairwise (compatible L F)) :
    ∀ S : Mask α, Sub S U → (∀ x ∈ l, ∀ z, S z → ¬add x (F x) z) →
      l.length + gap M I U ≤ gap M I S := by
  induction l with
  | nil =>
    intro S su _
    simpa using anti (M := M) xs full I su
  | cons x l ih =>
    intro S su safe
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    let T := join S (L x)
    have inx := inside x (by simp)
    have sub : Sub (add x T) U := by
      intro z h
      rcases h with h|h|h
      · exact inx z (.inl h)
      · exact su z h
      · exact inx z (.inr h)
    have next := ih (fun y h => inside y (by simp [h])) (fun y h => loss y (by simp [h]))
      (fun y h => gain y (by simp [h])) (fun y h => ok y (by simp [h])) tail (add x T) sub (by
        intro y hy z hz
        rcases hz with h|h|h
        · exact head y hy z (.inl h)
        · exact safe y (by simp [hy]) z h
        · exact head y hy z (.inr h))
    have inc : M.r T < M.r (add x T) := by
      apply Rank.smaller _ (gain x (by simp))
      intro z h
      exact Or.inl ⟨sub z (.inr h), h.elim (safe x (by simp) z) (ok x (by simp) z)⟩
    have dec : M.r (add x (join T I)) ≤ M.r (join T I) := by
      apply Nat.le_of_not_gt
      intro h
      exact Nat.not_lt_of_ge (loss x (by simp)) (Rank.smaller (fun _ a => a.imp_left Or.inr) h)
    have earlier := anti (M := M) xs full I (show Sub S T from fun _ => Or.inl)
    have mono := HiddenHierarchy.mono M xs full (show Sub (add x T) (join (add x T) I) from
      fun _ => Or.inl)
    unfold gap at *
    rw [show join (add x T) I = add x (join T I) by funext a; simp [join,add,or_assoc]] at *
    simp only [List.length_cons]
    omega

/-- Remove paid labels only from the requirements. They may still be tested.
The extra cost is their marginal rank after contracting I. -/
theorem paid (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (I J U C : Mask α) (L F : α → Mask α) (l : List α)
    (inside : ∀ x ∈ l, Sub (add x (L x)) U)
    (loss : ∀ x ∈ l, M.r (add x (join (L x) I)) ≤ M.r (join (L x) I))
    (gain : ∀ x ∈ l, let H := fun z => U z ∧ ¬add x (F x) z;
                      M.r (join H J) < M.r (add x (join H J)))
    (ok : ∀ x ∈ l, clean (fun a z => L a z ∧ ¬ C z) F x)
    (order : l.Pairwise (compatible (fun a z => L a z ∧ ¬ C z) F))
    (K : Mask α) (ku : Sub K U)
    (safe : ∀ x ∈ l, ∀ z, K z → ¬add x (F x) z) :
    l.length + gap M I U ≤ gap M (join I C) K := by
  have inc : gap M I U ≤ gap M (join I C) U := by
    have := HiddenHierarchy.mono M xs full
      (show Sub (join U I) (join U (join I C)) from fun _ a => a.imp_right Or.inl)
    unfold gap
    omega
  refine Nat.le_trans (Nat.add_le_add_left inc l.length)
    (bound M xs full (join I C) J U (fun a z => L a z ∧ ¬ C z) F l ?_ ?_ gain ok order K ku safe)
  · exact fun x hx z h => inside x hx z (h.imp_right And.left)
  intro x hx
  apply Nat.le_of_not_gt
  intro h
  exact Nat.not_lt_of_ge (loss x hx) (Rank.smaller (by
    intro z hz; simp only [join] at *; grind) h)

/-- Keep tests in active columns only when every column they could
obstruct at or after their position is inactive. -/
theorem activation {β : Type} (M : Rank α) (xs : List α) (full : ∀ a, a ∈ xs)
    (I J U C K : Mask α) (L F : α → Mask α) (l : List α)
    (inside : ∀ x ∈ l, Sub (add x (L x)) U)
    (loss : ∀ x ∈ l, M.r (add x (join (L x) I)) ≤ M.r (join (L x) I))
    (gain : ∀ x ∈ l, let H := fun z => U z ∧ ¬add x (F x) z;
                      M.r (join H J) < M.r (add x (join H J)))
    (ku : Sub K U) (safe : ∀ x ∈ l, ∀ z, K z → ¬add x (F x) z)
    (p : α → Nat) (col : α → β) (active : Mask β) (on : ∀ x ∈ l, active (col x))
    (later : ∀ x ∈ l, ∀ z, F x z → p x < p z)
    (sorted : l.Pairwise fun x y => p x < p y)
    (first : ∀ x ∈ l, ∀ y ∈ l, p x ≤ p y →
      ∀ z, L x z → ¬C z → add y (F y) z → ¬active (col y)) :
    l.length + gap M I U ≤ gap M (join I C) K := by
  apply paid M xs full I J U C L F l inside loss gain _ _ K ku safe
  · intro x hx z h clash
    exact first x hx x hx (Nat.le_refl _) z h.1 h.2 clash (on x hx)
  · refine sorted.imp_of_mem ?_
    intro x y hx hy lt z mem clash
    rcases mem with rfl|h
    · rcases clash with rfl|f
      · omega
      · have := later y hy _ f
        omega
    · exact first x hx y hy (Nat.le_of_lt lt) z h.1 h.2 clash (on y hy)

end LinearMatroid.ConflictScan
