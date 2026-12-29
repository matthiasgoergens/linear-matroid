import LinearMatroid.PacketFlip

/-! Overlapping blocks. One restoration preserves all sufficiently
late winners simultaneously, before choosing the witnessing block. -/
namespace LinearMatroid.BlockRestore
open Classical PacketSplice SwapComponents
noncomputable section
variable {α ι : Type}

def exposed (B : ι → Mask α) (W : Mask α) (t : α → Nat) (x : α) :=
  ¬ W x ∧ ∀ i, B i x → ∃ y, B i y ∧ W y ∧ t x < t y

def terminal (B : ι → Mask α) (W : Mask α) (t w : α → Nat) (x : α) :=
  ∃ i, B i x ∧ ∀ y, B i y → W y → t y ≤ w x

theorem alternative {n : Nat} {id f t s w : α → Nat} {M : Rank α}
    (cap : ∀ z, id z < n) (B : ι → Mask α) (x : α)
    (low : ∀ z, t z ≤ s z) (high : ∀ z, s z ≤ f z)
    (only : ∀ z, s z ≤ max (t z) (f x))
    (hit : s x = f x) (early : f x ≤ w x)
    (lost : ¬win M (key n id f) x) :
    terminal B (win M (key n id t)) t w x ∨
      exposed B (win M (key n id s)) s x := by
  by_cases h : terminal B (win M (key n id t)) t w x
  · exact .inl h
  right
  constructor
  · intro hx
    apply lost
    apply Rank.smaller (B := fun z => key n id s z < key n id s x) _ hx
    intro z hz
    have := high z
    rw [lt cap] at hz ⊢
    omega
  · intro i m
    have e : ∃ y, B i y ∧ win M (key n id t) y ∧ w x < t y := by
      apply Classical.byContradiction
      intro no
      exact h ⟨i,m,fun y r a => Nat.le_of_not_gt (fun v => no ⟨y,r,a,v⟩)⟩
    obtain ⟨y,r,a,v⟩ := e
    have sep := Nat.lt_of_le_of_lt early v
    have kept := (PacketFlip.restore sep (Nat.le_of_eq hit.symm) low high only).2
    exact ⟨y,r,(PacketAnchors.witness cap low high x y hit kept sep lost a).2.2,
      by omega⟩

/-- Between the earliest charged winner x and the last charged
winner y of a block there is no sampled position, excluding x. -/
theorem gap (B S W : Mask α) (w t : α → Nat)
    (pool : ∀ z y, B z → B y → S z → w z ≤ w y → w z ≤ t y)
    {x y : α} (last : ∀ y, B y → W y → t y ≤ w x)
    (by' : B y) (wy : W y) :
    ∀ z, B z → w x < w z → w z ≤ w y → ¬ S z := by
  intro z bz lo hi sz
  exact Nat.not_lt_of_ge (Nat.le_trans (pool z y bz by' sz hi) (last y by' wy)) lo

/-- Fix all other coins. At inclusion probability 1/D the absent
outcome has weight D-1. A nonterminal promotion requires exposure
on the present outcome. -/
theorem price (D u v a b : Nat) (present : v = 0) (test : u ≤ a + b) :
    (D-1)*u + v ≤ (D-1)*a + (D-1)*b := by
  rw [present,Nat.add_zero,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ test

/-- Marginals of the excess rank after deleting a subset of the
reference basis. The free rows assumption says each undeleted
basis element contributes one on the bare remaining basis. -/
def extra (M : Rank α) (A L : Mask α) :=
  M.r (fun z => A z ∨ L z) - M.r A

theorem marginal (M : Rank α) (L A B : Mask α) (x : α)
    (sub : Sub A B)
    (freeA : M.r (add x A) = M.r A + 1)
    (freeB : M.r (add x B) = M.r B + 1)
    (loA : M.r A ≤ M.r (fun z => A z ∨ L z))
    (loB : M.r B ≤ M.r (fun z => B z ∨ L z))
    (loAx : M.r (add x A) ≤ M.r (fun z => add x A z ∨ L z))
    (loBx : M.r (add x B) ≤ M.r (fun z => add x B z ∨ L z)) :
    extra M (add x A) L ≤ extra M A L ∧
    extra M A L + extra M (add x B) L ≤ extra M B L + extra M (add x A) L := by
  have eq (S : Mask α) : (fun z => add x S z ∨ L z) =
      add x (fun z => S z ∨ L z) := by funext z; simp [add, or_assoc]
  have st := M.step x (fun z => A z ∨ L z)
  have dim := M.diminish x (fun z => A z ∨ L z) (fun z => B z ∨ L z)
    (fun z h => Or.imp (sub z) id h)
  simp only [extra, eq] at *
  omega

/-- Two excess ranks determine the new greedy test. -/
theorem probe (M : Rank α) (A L : Mask α) (x : α)
    (lo : M.r A ≤ M.r (fun z => A z ∨ L z)) :
    M.r (fun z => A z ∨ L z) < M.r (add x (fun z => A z ∨ L z)) ↔
      extra M A L < extra M A (add x L) := by
  have eq : (fun z => A z ∨ add x L z) =
      add x (fun z => A z ∨ L z) := by funext z; simp [add]; grind
  simp only [extra, eq]
  omega

end
end LinearMatroid.BlockRestore
