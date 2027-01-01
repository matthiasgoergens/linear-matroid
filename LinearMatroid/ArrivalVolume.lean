import LinearMatroid.Cover

/-! A release is a record if the element wins just after it arrives.
The sample has arrived first. The survivor replay interleaves the
surviving sample labels with the surviving outside arrivals. -/
namespace LinearMatroid.ArrivalVolume
open Classical
noncomputable section
variable {α : Type}

def record (M : Rank α) (cheap : α → Mask α) (x : α) (P : Mask α) : Prop :=
  let A := fun y => P y ∧ cheap x y
  M.r A < M.r (add x A)

theorem earlier {M : Rank α} {cheap : α → Mask α} {x : α} {P Q : Mask α}
    (sub : Sub P Q) (h : record M cheap x Q) : record M cheap x P :=
  Rank.smaller (fun y a => ⟨sub y a.1,a.2⟩) h

/-- All later records survive. Their earlier arrivals on replay are a
subset of the original ones. Lists store the earliest arrival last. -/
theorem replay (M : Rank α) (cheap : α → Mask α) (S : Mask α)
    (xs : List α) (P : α → List α → Mask α)
    (sub : ∀ x t, Sub (P x t) (fun y => S y ∨ y ∈ t)) :
    tally (fun x t => record M cheap x (fun y => S y ∨ y ∈ t)) xs ≤
    tally (fun x t => record M cheap x S ∧ record M cheap x (P x t)) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have h (a : record M cheap x (fun y => S y ∨ y ∈ t)) :
        record M cheap x S ∧ record M cheap x (P x t) :=
      ⟨earlier (fun _ b => Or.inl b) a, earlier (sub x t) a⟩
    simp only [tally]
    split <;> split <;> grind

/-- At a fixed sampling probability u/d, assign each label a
fractional basis coordinate w/d. Inside the sampled closure, use the
fractional rank bound. Outside it, pay at most u per element. -/
theorem envelope (xs : List α) (w : α → Nat) (C : Mask α) (u cap : Nat)
    (feasible : (xs.map (fun x => if C x then w x else 0)).sum ≤ cap) :
    (xs.map (fun x => min u (w x))).sum ≤ cap + u * sizeOfMask (fun x => ¬ C x) xs := by
  unfold sizeOfMask
  induction xs generalizing cap with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons,List.sum_cons,tally] at *
    by_cases h : C x
    · simp [h] at feasible ⊢
      specialize ih (cap-w x) (by omega)
      omega
    · simp [h] at feasible ⊢
      specialize ih cap feasible
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Each dyadic sample rate charges the integral on the next larger
interval. The rank curve is monotone. -/
theorem bands (f : Nat → Nat) (k : Nat)
    (mono : ∀ i, f (i+1) ≤ f i) :
    (List.range k |>.map (fun i => f (i+1)) |>.sum) ≤
    (List.range k |>.map f |>.sum) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton]
    exact Nat.add_le_add ih (mono k)

end
end LinearMatroid.ArrivalVolume
