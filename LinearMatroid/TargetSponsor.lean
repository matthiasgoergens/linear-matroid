import LinearMatroid.BatchCaps
import LinearMatroid.BlockSponsor

/-! Sample the desired winner identities. Turning on one key may
activate two extra rows and may also revoke earlier releases. -/
namespace LinearMatroid.TargetSponsor
open Classical PairCert CrossRelease BlockSponsor ReleaseTail
noncomputable section
variable {α : Type}

def pays (M : Rank α) (B : Mask α) (tails : α → List α)
    (R : Mask α → Mask α) (x : α) (S : Mask α) : Rat :=
  if wins M B x (tails x) (R (add x S)) then 1 else 0

theorem amplify (M : Rank α) (B : Mask α) (tails : α → List α)
    (R : Mask α → Mask α) (p : Rat) (E : Ground α) :
    let f := pays M B tails R
    mean p (totalPay (fun x => gated x (f x)) E.xs) E.xs (fun _ => False) =
      p * mean p (totalPay f E.xs) E.xs (fun _ => False) := by
  apply BlockSponsor.charge _ _ _ _ E.nd
  intro x S
  have eq : add x (add x S) = add x S := by funext z; simp [add]
  simp only [pays,eq]

theorem report (M : Rank α) (B : Mask α) (tails : α → List α)
    (R : Mask α → Mask α) (x : α) (S : Mask α)
    (extra : ∃ J : List α, J.length ≤ 2 ∧ Sub (R (add x S)) (fun z => R S z ∨ z ∈ J))
    (h : pays M B tails R x S = 1) :
    ∃ J : List α, J.length ≤ 2 ∧ wins M B x (tails x) (fun z => R S z ∨ z ∈ J) := by
  obtain ⟨J,l,s⟩ := extra
  refine ⟨J,l,CrossRelease.mono M B x (tails x) s ?_⟩
  unfold pays at h
  split at h <;> grind

theorem count (E : Ground α) (S T X Y : Mask α) (a b : Nat)
    (left : card E (fun x => S x ∧ ¬ T x) ≤ a)
    (right : card E (fun x => X x ∧ ¬ Y x) ≤ b) :
    card E (fun x => S x ∧ X x) ≤ card E (fun x => T x ∧ Y x) + a + b := by
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add_left left _) right)
  unfold card sizeOfMask
  induction E.xs with
  | nil => simp [tally]
  | cons x xs ih =>
    simp only [tally]
    grind

/-- Set-valued releases have unit size growth. This transfers the
row-change budget to a bound on the change of the free answer. -/
theorem move (E : Ground α) (F : Mask α → Mask α)
    (inc : ∀ A B, Sub A B → Sub (F A) (F B))
    (size : ∀ A, card E (F A) = card E A)
    (A B : Mask α) :
    card E (fun x => F A x ∧ ¬ F B x) ≤ card E (fun x => A x ∧ ¬ B x) := by
  let U : Mask α := fun x => A x ∨ B x
  have u := inc A U (fun _ h => .inl h)
  have v := inc B U (fun _ h => .inr h)
  have d : card E (fun x => F A x ∧ ¬ F B x) + card E (F B) ≤ card E (F U) := by
    unfold card sizeOfMask
    induction E.xs with
    | nil => simp [tally]
    | cons x xs ih =>
      have := u x
      have := v x
      simp only [tally]
      grind
  have h : card E U = card E (fun x => A x ∧ ¬ B x) + card E B := by
    unfold card sizeOfMask U
    induction E.xs with
    | nil => simp [tally]
    | cons x xs ih =>
      simp only [tally]
      grind
  rw [size,size,h] at d
  omega

end
end LinearMatroid.TargetSponsor
