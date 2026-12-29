import LinearMatroid.LocalTimes

/-! Recover the spanning cut of every omitted loser, even if every
label's public cell is a noisy version of its rank. -/
namespace LinearMatroid.CoarseThreshold
open LocalTimes
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
  (p c : α → Nat) (S : Mask α)
def below (p : α → Nat) (k : Nat) : Mask α := fun y => p y ≤ k
def visible (c : α → Nat) (S : Mask α) (k : Nat) : Mask α :=
  fun y => c y ≤ k ∧ ¬ S y

include full in
theorem restore (lost : ∀ y, S y → spans M (fun z => p z < p y) y)
    (k : Nat) (x : α) (hit : spans M (below p k) x) :
    spans M (visible p S k) x := by
  apply through xs full hit
  intro y hy
  unfold below at hy
  suffices aux : ∀ j z, p z ≤ k → p z < j → spans M (visible p S k) z from
    aux (p y+1) y hy (Nat.lt_succ_self _)
  intro j
  induction j with
  | zero => intro z a b; omega
  | succ j ih =>
    intro z a b
    by_cases h : S z
    · apply through xs full (lost z h)
      intro u hu
      change p u < p z at hu
      exact ih u (by omega) (by omega)
    · have eq : add z (visible p S k) = visible p S k := by
        funext u
        apply propext
        exact ⟨fun q => q.elim (fun e => e.symm ▸ (show visible p S k z from ⟨a,h⟩)) id,
          fun q => Or.inr q⟩
      unfold spans
      rw [eq]
      omega

/- A true cut k and the first visible spanning cell b differ by
at most the maximum cell noise e, simultaneously for all omitted losers. -/
include full in
theorem decode (lost : ∀ y, S y → spans M (fun z => p z < p y) y)
    (e : Nat) (noise : ∀ y, ¬ S y → c y ≤ p y + e ∧ p y ≤ c y + e)
    (x : α) (k b : Nat)
    (trueCut : ∀ j, spans M (below p j) x ↔ k ≤ j)
    (readCut : ∀ j, spans M (visible c S j) x ↔ b ≤ j) :
    b ≤ k + e ∧ k ≤ b + e := by
  constructor
  · apply (readCut _).mp
    have v := restore M xs full p S lost k x ((trueCut k).mpr (Nat.le_refl _))
    intro inc
    apply v
    apply Rank.smaller _ inc
    intro y hy
    obtain ⟨a,h⟩ := hy
    have := (noise y h).1
    exact ⟨by omega,h⟩
  · apply (trueCut _).mp
    intro inc
    apply (readCut b).mpr (Nat.le_refl _)
    apply Rank.smaller _ inc
    intro y hy
    obtain ⟨a,h⟩ := hy
    have := (noise y h).2
    unfold below
    omega

theorem window (u v k b e g : Nat)
    (noise : u ≤ v + e ∧ v ≤ u + e) (near : k ≤ v ∧ v ≤ k + g)
    (read : b ≤ k + e ∧ k ≤ b + e) :
    b ≤ u + 2*e ∧ u ≤ b + g + 2*e := by omega

end LinearMatroid.CoarseThreshold
