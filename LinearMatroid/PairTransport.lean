import LinearMatroid.LocalOrder

/-! Transport sample membership rules by counting only missing
source winners. Lists can be truncated to any cheap prefix. -/
namespace LinearMatroid.PairTransport
open Classical
noncomputable section
variable {α : Type}

def passes (M : Rank α) (S : Mask α) (x : α) (t : List α) :=
  M.r (seen S t) < M.r (add x (seen S t))

theorem transport (M : Rank α) (S T Z : Mask α) (xs : List α) :
    tally (fun x t => takeItem M T x t ∧ ¬ Z x) xs ≤
    sizeOfMask (fun x => S x ∧ ¬ T x ∧ Z x) xs +
    tally (fun x t => passes M S x t ∧ ¬ Z x) xs := by
  let U : Mask α := fun x => S x ∨ T x
  have mono : tally (takeItem M T) xs ≤ tally (takeItem M U) xs := by
    rw [greedy_rank,greedy_rank]
    have e := LocalOrder.total M (seen T xs) U xs
    rw [show LocalOrder.pool (seen T xs) U xs = seen U xs by
      funext x; simp [LocalOrder.pool,seen,U]; grind] at e
    omega
  suffices tally (fun x t => takeItem M T x t ∧ ¬ Z x) xs + tally (takeItem M U) xs ≤
      sizeOfMask (fun x => S x ∧ ¬ T x ∧ Z x) xs +
      tally (fun x t => passes M S x t ∧ ¬ Z x) xs + tally (takeItem M T) xs by omega
  clear mono
  induction xs with
  | nil => simp [tally,sizeOfMask]
  | cons x t ih =>
    have u : takeItem M U x t → passes M S x t :=
      fun w => Rank.smaller (fun y hy => ⟨hy.1,Or.inl hy.2⟩) w.2
    have v : T x → takeItem M U x t → takeItem M T x t :=
      restrict_take (fun _ h => Or.inr h)
    have w : takeItem M U x t → S x ∨ T x := fun h => h.1
    simp only [sizeOfMask,tally] at *
    grind

/-- Add the target before deleting the unwanted source labels.
At most one old marked winner is lost per new unmarked entrant,
after allowing for new marked labels in the budget. -/
theorem missed (M : Rank α) (S T Z : Mask α) (xs : List α) :
    tally (fun x t => T x ∧ Z x ∧ ¬ takeItem M T x t) xs ≤
    tally (fun x t => S x ∧ Z x ∧ ¬ takeItem M S x t) xs +
    sizeOfMask (fun x => T x ∧ ¬ S x ∧ Z x) xs +
    tally (fun x t => passes M S x t ∧ ¬ S x ∧ ¬ Z x) xs := by
  let U : Mask α := fun x => S x ∨ T x
  have mono : tally (takeItem M S) xs ≤ tally (takeItem M U) xs := by
    rw [greedy_rank,greedy_rank]
    have e := LocalOrder.total M (seen S xs) U xs
    rw [show LocalOrder.pool (seen S xs) U xs = seen U xs by
      funext x; simp [LocalOrder.pool,seen,U]; grind] at e
    omega
  suffices tally (fun x t => T x ∧ Z x ∧ ¬ takeItem M T x t) xs + tally (takeItem M U) xs ≤
      tally (fun x t => S x ∧ Z x ∧ ¬ takeItem M S x t) xs +
      sizeOfMask (fun x => T x ∧ ¬ S x ∧ Z x) xs +
      tally (fun x t => passes M S x t ∧ ¬ S x ∧ ¬ Z x) xs +
      tally (takeItem M S) xs by omega
  clear mono
  induction xs with
  | nil => simp [tally,sizeOfMask]
  | cons x t ih =>
    have u : takeItem M U x t → passes M S x t :=
      fun w => Rank.smaller (fun y hy => ⟨hy.1,Or.inl hy.2⟩) w.2
    have v : T x → takeItem M U x t → takeItem M T x t :=
      restrict_take (fun _ h => Or.inr h)
    have a : S x → takeItem M U x t → takeItem M S x t :=
      restrict_take (fun _ h => Or.inl h)
    have w : takeItem M U x t → S x ∨ T x := fun h => h.1
    simp only [sizeOfMask,tally] at *
    grind

end

/-- Preserve the first marked bit. Only the second can be lost.
The target can use either equal or opposite bits. -/
def adjust (first same a b : Bool) : Bool × Bool :=
  let c := if first then a else (b == same)
  (c,c == same)

def lost (x y same a b : Bool) : Nat :=
  let t := adjust x same a b
  (if x && a && !t.1 then 1 else 0) + (if y && b && !t.2 then 1 else 0)

theorem pairCost (x y same : Bool) :
    lost x y same false false + lost x y same false true +
    lost x y same true false + lost x y same true true =
    (if x && y then 1 else 0) := by
  cases x <;> cases y <;> cases same <;> decide

theorem fair (x same : Bool) :
    ([(false,false),(false,true),(true,false),(true,true)].map
      fun ab => (adjust x same ab.1 ab.2).1).count true = 2 := by
  cases x <;> cases same <;> decide

end LinearMatroid.PairTransport
