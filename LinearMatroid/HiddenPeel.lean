import LinearMatroid.ContextSuspend
import LinearMatroid.MarkLevels

/-! A target with a hidden exception set need not be a winner. The first
live member of its cocircuit has an ordinary short proof in the restriction. -/
namespace LinearMatroid.HiddenPeel
open Classical
noncomputable section
variable {V : Type}

def cones (up : V → Mask V) (l : List V) : Mask V :=
  fun a => ∃ b ∈ l, up b a

def eligible (M : Rank V) (up : V → Mask V) (pos : V → Nat)
    (live : Mask V) (budget : Nat) (y : V) :=
  live y ∧ ∃ l : List V, l.length ≤ budget ∧
    (∀ a ∈ l, pos y < pos a) ∧
    let pool := fun a => live a ∧ ¬up y a ∧ ¬cones up l a
    M.r pool < M.r (add y pool)

/-- Only the still live exceptions are needed. Endpoints of known paths
may already have been deleted. -/
theorem redirect (M : Rank V) (up : V → Mask V) (pos : V → Nat)
    (refl : ∀ a, up a a) (live cut : Mask V)
    (x y : V) (tags extra : List V)
    (credit : ∀ a, live a → cut a → up x a ∨ cones up tags a ∨ a ∈ extra)
    (row : ∀ a, cut a → M.r (fun v => ¬cut v) < M.r (add a (fun v => ¬cut v)))
    (cy : cut y) (ly : live y)
    (first : ∀ a ∈ x :: (tags ++ extra), a ≠ y → pos y < pos a) :
    eligible M up pos live (1 + tags.length + extra.length) y := by
  let l := x :: (tags ++ extra)
  refine ⟨ly, l.filter (fun a => decide (a ≠ y)), ?_, ?_, ?_⟩
  · apply Nat.le_trans (List.length_filter_le _ _)
    simp [l]; omega
  · intro a h
    obtain ⟨m,b⟩ := List.mem_filter.mp h
    exact first a m (of_decide_eq_true b)
  · apply Rank.smaller _ (row y cy)
    rintro a ⟨la,ny,nl⟩ ca
    have hit (v : V) (m : v ∈ l) (p : up v a) : False := by
      by_cases e : v = y
      · exact ny (e ▸ p)
      exact nl ⟨v,List.mem_filter.mpr ⟨m,decide_eq_true e⟩,p⟩
    rcases credit a la ca with h|⟨z,m,h⟩|m
    · exact hit x (by simp [l]) h
    · exact hit z (by simp [l,m]) h
    · exact hit a (by simp [l,m]) (refl a)

/-- Before x disappears, every successful round consumes a fresh position
from a single short list. No independence across targets is needed. -/
theorem exhaustion (xs : List V) (t : Nat) (next : Nat → V)
    (mem : ∀ i, i < t → next i ∈ xs)
    (live : ∀ i j, i < j → j < t → next i ≠ next j)
    (long : xs.length < t) : False := by
  have incl : (List.range t).map next ⊆ xs := by
    intro x m
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    exact mem i (List.mem_range.mp u)
  have uniq : ((List.range t).map next).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {_ _} _ m h => live _ _ h (List.mem_range.mp m)) List.pairwise_lt_range
  have h := uniq.length_le_of_subset incl
  simp only [List.length_map,List.length_range] at h
  omega

end
end LinearMatroid.HiddenPeel

namespace LinearMatroid.HiddenPeel

/-- A target may fail to be removed because its current first live member
was missed. Pay for these uncovered targets separately. -/
theorem budget (h w : Nat → Nat) (s b rounds z credited uncovered : Nat)
    (opt : 97*b ≤ s) (loss : s ≤ 96*b + z) (start : h 0 = b)
    (step : ∀ i, i < rounds → h (i+1) ≤ h i + w i)
    (nom : ∀ i, i < rounds → w i ≤ 96*h i + z)
    (cover : credited + b ≤ s + h rounds + uncovered) :
    credited ≤ (97 + 2 * 97^rounds)*z + uncovered := by
  have h1 := ContextSuspend.priced h w s b rounds z (credited - uncovered)
    opt loss start step nom (by omega)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

/-- Choose the best observable score. The errors made by that round
can be bounded by the total across rounds, even after adaptive choice. -/
theorem chosen (size mistakes paid localErrors z : Nat)
    (score : size = z + 96 * paid) (restore : mistakes ≤ paid + localErrors) :
    size + 96 * localErrors ≥ z + 96 * mistakes := by omega

end LinearMatroid.HiddenPeel

namespace LinearMatroid.HiddenPeel

/-- Score in fifths. Give the initial loser guess its full size credit,
then charge the actual initial winners once, whatever option is chosen. -/
theorem gross (h w : Nat → Nat) (s rounds z credited uncovered : Nat)
    (loss : 5*s ≤ z) (start : h 0 = 0)
    (step : ∀ i, i < rounds → h (i+1) ≤ h i + w i)
    (nom : ∀ i, i < rounds → 5*w i ≤ 64*h i + z)
    (cover : credited ≤ s + h rounds + uncovered) :
    5*credited ≤ (1 + 14^rounds)*z + 5*uncovered := by
  have bound (i : Nat) (le : i ≤ rounds) :
      5*h i + z ≤ 14^i*z := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have := step i le
      have := nom i le
      specialize ih (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (14^i), Nat.mul_assoc]
      omega
  have := bound rounds (Nat.le_refl _)
  rw [Nat.add_mul]
  omega

/-- Summed over equally weighted outcomes, or multiplied through by
a common denominator. The chosen option may depend on every outcome. -/
theorem absorb (size mistakes initial errors s z : Nat)
    (rare : 13*initial ≤ s) (option : 5*s ≤ z)
    (pay : z + 64*mistakes ≤ 5*size + 64*(initial+errors)) :
    z + 65*64*mistakes ≤ 65*5*size + 65*64*errors := by omega

end LinearMatroid.HiddenPeel
