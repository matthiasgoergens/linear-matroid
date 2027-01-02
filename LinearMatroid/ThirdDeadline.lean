import LinearMatroid.ExchangeCuts

/-! A weakly optimal basis reveals, without comparing prices, every
element which greedy can select first in its own tie block. -/
namespace LinearMatroid.Runnable.ExchangeCuts.ThirdDeadline
variable {r : List Nat → Nat} (law : Lawful r)
variable {C E B : List Nat}

def first (r : List Nat → Nat) (C E B : List Nat) (w : Nat → Nat) (y : Nat) :=
  y ∈ B ∨ ∃ x, Exchange r C E B x y ∧ w x = w y

include law in
theorem recover (base : Basis r C E B) (w : Nat → Nat)
    (optimal : ∀ x z, Exchange r C E B x z → w x ≤ w z)
    (y : Nat) (hy : y ∈ E) :
    let P := E.filter (fun z => decide (w z < w y)) ++ C
    first r C E B w y ↔ r P < r (y :: P) := by
  let p := fun z => decide (w z < w y)
  let q := fun z => decide (w z < w y ∨ z = y)
  have pre : ∀ x z, Exchange r C E B x z → p z = true → p x = true := by
    intro x z h hz
    exact decide_eq_true (Nat.lt_of_le_of_lt (optimal x z h) (of_decide_eq_true hz))
  have hp := (tight law base p).mpr pre
  have eq := law.ext (E.filter q ++ C) (y :: (E.filter p ++ C))
    (by intro z; simp [p,q]; grind)
  change first r C E B w y ↔ r (E.filter p ++ C) < r (y :: (E.filter p ++ C))
  rw [← eq, hp]
  by_cases mem : y ∈ B
  · have le := mono law (A := B.filter q ++ C) (B := E.filter q ++ C)
      (by have := base.1; intro z; simp; grind)
    rw [restrictInd law base q] at le
    have sub : B.filter p = (B.filter q).filter p := by
      rw [List.filter_filter]
      congr 1
      funext z
      simp [p,q]; grind
    have lt : (B.filter p).length < (B.filter q).length := by
      rw [sub]
      exact List.length_filter_lt_length_iff_exists.mpr
        ⟨y, by simp [q,mem], by simp [p]⟩
    exact iff_of_true (.inl mem) (by omega)
  · have same : B.filter q = B.filter p := by
      apply List.filter_congr
      intro z hz
      have ne : z ≠ y := by grind
      simp [p,q,ne]
    have ht := tight law base q
    rw [same] at ht
    constructor
    · rintro (h | ⟨x,ex,e⟩)
      · contradiction
      have ne : x ≠ y := by have := ex.1; grind
      have lower := mono law (A := B.filter q ++ C) (B := E.filter q ++ C)
        (by have := base.1; intro z; simp; grind)
      rw [restrictInd law base q, same] at lower
      rcases Nat.eq_or_lt_of_le lower with h|h
      · have bad := ht.mp h.symm x y ex (by simp [q])
        simp [q,e,ne] at bad
      · exact h
    · intro gain
      apply Classical.byContradiction
      intro no
      have he := ht.mpr (by
        intro x z ex hz
        simp only [q,decide_eq_true_eq] at hz ⊢
        have lo := optimal x z ex
        rcases hz with lt|rfl
        · exact .inl (Nat.lt_of_le_of_lt lo lt)
        · exact .inl (Nat.lt_of_le_of_ne lo (fun e => no (.inr ⟨x,ex,e⟩))))
      omega

include law in
theorem certify (base : Basis r C E B) (w price : Nat → Nat)
    (optimal : ∀ x z, Exchange r C E B x z → w x ≤ w z)
    (early : ∀ z, w z ≤ price z) (y : Nat) (hy : y ∈ E)
    (fixed : w y = price y) (yes : first r C E B w y) :
    let P := E.filter (fun z => decide (price z < price y)) ++ C
    r P < r (y :: P) := by
  have h := (recover law base w optimal y hy).mp yes
  have sub : E.filter (fun z => decide (price z < price y)) ++ C ⊆
      E.filter (fun z => decide (w z < w y)) ++ C := by
    intro z
    have := early z
    simp; grind
  have := law.diminish y _ _ sub
  dsimp at *
  omega
end LinearMatroid.Runnable.ExchangeCuts.ThirdDeadline
