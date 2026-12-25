import LinearMatroid.Cover

/-! Decisions are predicates of an item and its cheaper tail.
A cap keeps only the earliest k positive increments. -/
namespace LinearMatroid.CappedMerge
open Classical
noncomputable section
variable {α : Type}
abbrev Bits (α : Type) := α → List α → Prop
def cut (k : Nat) (P : Bits α) : Bits α :=
  fun x t => P x t ∧ tally P t < k
def miss (P Q : Bits α) (xs : List α) :=
  tally (fun x t => P x t ∧ ¬ Q x t) xs

theorem total (P : Bits α) (xs : List α) (k : Nat) :
    tally (cut k P) xs = min k (tally P xs) := by
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    rw [tally,ih,tally]
    unfold cut
    split <;> split <;> grind

theorem triangle (P Q R : Bits α) (xs : List α) :
    miss P R xs ≤ miss P Q xs + miss Q R xs := by
  unfold miss
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    simp only [tally]
    split <;> split <;> split <;> grind

theorem stable (P Q : Bits α) (xs : List α) (k : Nat) :
    miss (cut k P) (cut k Q) xs ≤ miss P Q xs +
      ((tally Q xs - k) - (tally P xs - k)) := by
  induction xs with
  | nil => simp [miss,tally]
  | cons x t ih =>
    simp only [miss,cut,tally] at *
    by_cases p : P x t <;> by_cases q : Q x t <;>
      simp [p,q] at ih ⊢ <;> (try split) <;> omega

theorem equal (P Q : Bits α) (xs : List α) (k : Nat)
    (h : tally P xs = tally Q xs) :
    miss (cut k P) (cut k Q) xs ≤ miss P Q xs := by
  simpa [h] using stable P Q xs k

/-- Every actual winner is among the raw candidates. -/
theorem local_loss (G P : Bits α) (xs : List α) (k d : Nat)
    (sub : ∀ x t, G x t → P x t)
    (gap : ∀ t, (∃ a, xs = a ++ t) → min k (tally P t) ≤ tally G t + d) :
    (tally P xs ≤ k → miss G (cut k P) xs = 0) ∧
    miss G (cut k P) xs + min k (tally P xs) ≤ tally G xs + d := by
  induction xs with
  | nil => simp [miss,tally]
  | cons x t ih =>
    specialize ih (by
      rintro u ⟨a,rfl⟩
      exact gap u ⟨x::a,rfl⟩)
    have g := gap (x::t) ⟨[],rfl⟩
    have e := sub x t
    simp only [miss,cut,tally] at *
    by_cases p : P x t <;> by_cases q : G x t <;>
      simp [p,q] at g ⊢ <;> (try split) <;> grind

end
end LinearMatroid.CappedMerge
