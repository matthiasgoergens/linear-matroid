import LinearMatroid.Nomination
import LinearMatroid.Freeze

/-! Local prediction errors do not amplify under repeated contractions.
A fixed decreasing list is used even when some positions are inactive. -/
namespace LinearMatroid.Noisy
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def mistakes (W : Mask α) (P : α → List α → Prop) (xs : List α) :=
  tally (fun x t => W x ∧ ¬ P x t) xs

/-- The greedy solution with extra contractions only loses winners
among the remaining positions. This also bounds an arbitrary prediction. -/
theorem force (M : Rank α) (C A W R : Mask α) (xs : List α) :
    mistakes (join W R) (pick M C A) xs ≤
      mistakes W (pick M C A) xs +
      mistakes R (pick M (join C W) (fun x => A x ∧ ¬ W x)) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have sub : pick M (join C W) (fun x => A x ∧ ¬ W x) x t → pick M C A x t := by
      intro h
      refine ⟨h.1.1,Rank.smaller ?_ h.2⟩
      rintro y (a|⟨b,c⟩)
      · exact .inl (.inl a)
      by_cases w : W y
      · exact .inl (.inr w)
      exact .inr ⟨b,c,w⟩
    simp only [mistakes,tally,join] at ih ⊢
    grind

/-- Every suspended nomination wins in the restriction. Restoring all
of H can displace at most |H| such winners, regardless of their rows. -/
theorem suspended (M : Rank α) (C A W H : Mask α) (xs : List α)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → W x →
      pick M C (fun y => A y ∧ ¬ H y) x t) :
    mistakes W (pick M C A) xs ≤ sizeOfMask H xs := by
  let D : Mask α := fun y => A y ∧ ¬ H y
  have cnt : mistakes W (pick M C A) xs + tally (pick M C A) xs ≤
      sizeOfMask H xs + tally (pick M C D) xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have h := ih (fun y u ⟨a,e⟩ => wins y u ⟨x::a,by simp [e]⟩)
      have a : W x → pick M C D x t := wins x t ⟨[],rfl⟩
      have b (p : pick M C A x t) (q : ¬ H x) : pick M C D x t :=
        ⟨⟨p.1,q⟩,Rank.smaller (fun _ e => e.imp_right (fun z => ⟨z.1,z.2.1⟩)) p.2⟩
      simp only [mistakes,sizeOfMask,tally] at h ⊢
      grind
  have a := total M C A xs
  have b := total M C D xs
  have le := total M (pool C D xs) A xs
  have eq : pool (pool C D xs) A xs = pool C A xs := by
    funext y
    simp only [pool,seen,D]
    grind
  rw [eq] at le
  omega

/-- The expected growth recurrence for the successive distinct minima.
No independence across rounds is required. -/
theorem score (h : Nat → Nat) (d z : Nat) (start : h 0 = 0)
    (step : ∀ j, j < d → h (j+1) ≤ 97*h j + z) :
    96*h d + z ≤ 97^d * z := by
  induction d with
  | zero => simp [start]
  | succ d ih =>
    have := step d (by omega)
    specialize ih (fun j e => step j (by omega))
    rw [Nat.pow_succ,Nat.mul_comm (97^d),Nat.mul_assoc]
    omega

/-- Dual step phrased directly in primal rank. Deleting a proposed
loser cannot make a retained true winner lose. -/
theorem discard (M : Rank α) (C A W R : Mask α) (xs : List α) :
    mistakes (join W R) (fun x t => ¬ pick M C A x t) xs ≤
      mistakes W (fun x t => ¬ pick M C A x t) xs +
      mistakes R (fun x t => ¬ pick M C (fun y => A y ∧ ¬ W y) x t) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have sub (h : pick M C A x t) (nw : ¬ W x) :
        pick M C (fun y => A y ∧ ¬ W y) x t :=
      ⟨⟨h.1,nw⟩,Rank.smaller (fun _ e => e.imp_right (fun z => ⟨z.1,z.2.1⟩)) h.2⟩
    simp only [mistakes,tally,join] at ih ⊢
    grind

/-- A noisy pass guessing winners. Contracting a set that is independent
in the current minor charges only its actual false positives. -/
inductive Pass (M : Rank α) (xs : List α) :
    Mask α → Mask α → Mask α → Nat → Prop
  | stop {C A : Mask α} (empty : ∀ x, ¬ A x) :
      Pass M xs C A (fun _ => False) 0
  | step {C A W R : Mask α} {cost : Nat}
      (live : Sub W A)
      (indep : M.r (join C W) = M.r C + sizeOfMask W xs)
      (next : Pass M xs (join C W) (fun x => A x ∧ ¬ W x) R cost) :
      Pass M xs C A (join W R) (mistakes W (pick M C A) xs + cost)

theorem accumulate {M : Rank α} {xs : List α} {C A B : Mask α} {cost : Nat}
    (run : Pass M xs C A B cost) :
    mistakes B (pick M C A) xs ≤ cost := by
  induction run with
  | stop =>
    unfold mistakes
    induction xs <;> simp_all [tally]
  | step live indep next ih =>
    exact Nat.le_trans (force _ _ _ _ _ _) (Nat.add_le_add_left ih _)

end
end LinearMatroid.Noisy

namespace LinearMatroid.Noisy

theorem trim (w e i f : Nat) (size : w ≤ i+e) (wrong : f ≤ e) :
    w + 95*f ≤ i + 96*e := by omega

/-- Three-child repair with one unit of slack for dependent guesses. -/
theorem bootstrap (n b k s t u v : Nat) (orient : 2*b ≤ n)
    (accuracy : 95*k ≤ n) (sample : 16*s + b ≤ n)
    (dualSample : 3*t ≤ b+s) (outside : u ≤ 16*k)
    (dualKeep : v ≤ 3*(s+k)) :
    240*(t + v + (b+u)) ≤ 233*n := by omega

end LinearMatroid.Noisy
