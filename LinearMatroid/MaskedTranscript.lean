import LinearMatroid.MonotoneSlots

namespace LinearMatroid.MaskedTranscript

/-- For a node and mask value the bill is the cross-entropy against
the unmasked answer law. On a covered step this splits into a KL
term and the information gained about the advice given the mask.
Uncovered terms still have nonnegative KL and information. -/
structure Step where
  bill : Rat
  paid : Rat
  mask : Rat
  advice : Rat
  covered : Bool

def Valid (s : Step) : Prop :=
  0 ≤ s.mask ∧ 0 ≤ s.advice ∧
  (if s.covered then s.bill ≤ s.mask+s.advice ∧ s.paid = s.bill else s.paid = 0)

theorem sum (steps : List Step) (h : ∀ s ∈ steps, Valid s) :
    (steps.map Step.paid).sum ≤
    (steps.map Step.mask).sum + (steps.map Step.advice).sum := by
  induction steps with
  | nil => simp; grind
  | cons s ss ih =>
    have a := h s (by simp)
    have b := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons,List.sum_cons]
    unfold Valid at a
    split at a <;> grind

/-- The projection only shortens a covered exchange. -/
theorem shorten (rank : Nat → Nat)
    (step : ∀ i, rank (i+1) ≤ rank i + 1)
    (a b : Nat) (before : a ≤ b) : rank b - rank a ≤ b-a := by
  induction b with
  | zero => have : a = 0 := by omega
            simp [this]
  | succ b ih =>
    by_cases e : a = b+1
    · simp [e]
    have := ih (by omega)
    have := step b
    omega

/-- Tracing the factors for a common inverse coverage h. The
base variable includes all fixed information and coding constants. -/
theorem stages (h base contact paths final : Rat) (one : 1 ≤ h) (pos : 0 ≤ base)
    (first : contact ≤ h*base) (second : paths ≤ h*(base+contact))
    (third : final ≤ h*(base+contact+paths)) :
    paths + final ≤ 6*h*h*h*base := by
  have a := Rat.mul_nonneg (show 0 ≤ h-1 by grind) pos
  have b := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h*base-base by grind)
  have c := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h*h*base-h*base by grind)
  have d := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ h*base-contact by grind)
  have e := Rat.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ 2*h*h*base-paths by grind)
  grind

end LinearMatroid.MaskedTranscript
