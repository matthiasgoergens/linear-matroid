import LinearMatroid.MaskPrices
import LinearMatroid.UniversalPairs

/-! The spectral rounding step for an odd cut, in rational units. -/
namespace LinearMatroid.IdealMatching
open Posterior

theorem spectrum (xs : List Rat) (unit : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∃ j : Nat, ∃ p : Rat, 0 ≤ p ∧ p ≤ 1 ∧ xs.sum = j + p ∧
      var p ≤ (xs.map var).sum ∧ (xs.map var).sum + xs.sum ≤ xs.length := by
  induction xs with
  | nil => refine ⟨0,0,?_⟩; simp [var] <;> grind
  | cons x xs ih =>
    obtain ⟨a,b⟩ := unit x (by simp)
    obtain ⟨j,p,l,u,e,v,w⟩ := ih (fun y h => unit y (by simp [h]))
    have c := MaskPrices.combine x p a l b u
    have sq := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1-x by grind)
    have hi : var x + x ≤ 1 := by unfold var; grind
    simp only [List.sum_cons,List.map_cons,List.length_cons]
    split at c
    · exact ⟨j,x+p,by grind,by grind,by grind,by grind,by grind⟩
    · exact ⟨j+1,x+p-1,by grind,by grind,by grind,by grind,by grind⟩

/-- Only the nonzero eigenvalues of the principal submatrix are listed. -/
theorem oddCut (xs : List Rat) (unit : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1)
    (r k : Nat) (trace : xs.sum = (k : Rat) + 1/2) (rank : xs.length ≤ r) :
    1 ≤ 4 * (xs.map var).sum ∧
    4 * (xs.map var).sum ≤ 2 * (2*(r : Rat) - (2*k+1)) := by
  obtain ⟨j,p,l,u,e,v,w⟩ := spectrum xs unit
  have jk : j = k := by
    rcases Nat.lt_trichotomy j k with h|h|h
    · have : (j : Rat)+1 ≤ k := by exact_mod_cast h
      grind
    · exact h
    · have : (k : Rat)+1 ≤ j := by exact_mod_cast h
      grind
  subst j
  have hp : p = 1/2 := by grind
  rw [hp] at v
  have : (xs.length : Rat) ≤ r := by exact_mod_cast rank
  have ev : var (1/2) = 1/4 := by unfold var; grind
  rw [ev] at v
  grind

/-- The same matching pays for every row. -/
theorem predict {α β : Type} (rows : List β) (w : β → Rat) (mask : β → α → Bool)
    (ps : List (α × α)) (t : Rat)
    (cover : ∀ p ∈ ps, t ≤ UniversalPairs.dist rows w mask p)
    (a b : Rat) (pay : GaussianCut.sm rows
      (fun i => w i * GaussianCut.sm ps (UniversalPairs.cut (mask i))) ≤ 2*(a+b))
    (best : b ≤ a) : ps.length * t ≤ 4*a := by
  rw [UniversalPairs.crossing] at pay
  suffices ps.length * t ≤ GaussianCut.sm ps (UniversalPairs.dist rows w mask) by grind
  clear pay
  induction ps with
  | nil => simp [GaussianCut.sm] <;> grind
  | cons p ps ih =>
    have c := cover p (by simp)
    have e := ih (fun q h => cover q (by simp [h]))
    simp only [GaussianCut.sm,List.map_cons,List.sum_cons,List.length_cons] at *
    grind

end LinearMatroid.IdealMatching

namespace LinearMatroid.IdealMatching
variable {α : Type}

/-- Inside one narrow score bucket, two comparable steps force a
third. The relation includes equality. -/
theorem chainStep (rel : α → α → Prop) (D : α → α → Rat) (t : Rat)
    (triangle : ∀ x y z, D x z ≤ D x y + D y z)
    (separate : ∀ x y, ¬rel x y → t ≤ D x y)
    (narrow : ∀ x y, rel x y → 2*D x y < t)
    (x y z : α) (xy : rel x y) (yz : rel y z) : rel x z := by
  apply Classical.byContradiction
  intro h
  have := separate x z h
  have := narrow x y xy
  have := narrow y z yz
  have := triangle x y z
  grind

/-- With grid width w = t/(4L), the per-bucket estimate pays for
both local predictions and both changes of order. -/
theorem chains (w L t K a b loss : Rat) (pos : 0 < L)
    (grid : t = 4*L*w) (cut : t*K ≤ L*(2*a+2*w*K))
    (best : b ≤ a) (move : w*loss ≤ a+b+2*w*K) : w*loss ≤ 4*a := by
  have : w*K ≤ a := by
    apply Classical.byContradiction
    intro h
    have := Rat.mul_pos pos (show 0 < w*K-a by grind)
    rw [grid] at cut
    grind
  grind

end LinearMatroid.IdealMatching
