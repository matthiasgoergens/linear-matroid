import LinearMatroid.CrossContext
import LinearMatroid.SquareRepair

/-! Uniform loss estimates for an arbitrary later release. -/
namespace LinearMatroid.ReleaseContext
open Classical LocalOrder Freeze Repair SquareRepair
noncomputable section
variable {α : Type}

/-- A smaller row set (contract U) and a smaller challenger set W
cannot increase the number of winning challengers. -/
theorem shrink (M : Rank α) (B U W X : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (more : Sub W X) (dis : ∀ x, W x → ¬B x) :
    tally (fun x t => W x ∧ corner M B U W x t) xs ≤
      errors M B (join B X) xs := by
  refine Nat.le_trans ?_ (inherit_error M B (join B W) (join B X)
    (fun _ h => Or.inl h) (fun y h => h.imp_right (more y)) xs full)
  clear full
  unfold errors
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have h (a : W x ∧ corner M B U W x t) :
        ¬ B x ∧ takeItem M (join B W) x t :=
      ⟨dis x a.1, release M B U W x t a.2⟩
    simp only [tally]
    grind

/-- Pay once on the full block test X. The same price bounds the loss
for every contracted row set U, local pool L and available subset W. -/
theorem uniformLoss (M : Rank α) (B U W X L : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (more : Sub W X) (dis : ∀ x, W x → ¬B x)
    (rows : ∀ x, B x → ¬U x → L x)
    (size : tally (pick M U L) xs = tally (pick M U (join L W)) xs) :
    tally (fun x t => pick M U L x t ∧ ¬pick M U (join L W) x t) xs ≤
      errors M B (join B X) xs :=
  Nat.le_trans (CrossContext.leakage M xs U (fun x => B x ∧ ¬U x) L W
    (fun x h => rows x h.1 h.2) size) (shrink M B U W X xs full more dis)

def miss (xs : List α) (P G : Mask α) :=
  sizeOfMask (fun x => P x ∧ ¬G x) xs

/-- On R we know the bound in the opposite direction from duality.
Balance within that side suffices to reverse it. -/
theorem combine (xs : List α) (PT PR HT HR G : Mask α)
    (k other z dualZ : Nat)
    (balance : sizeOfMask PR xs = sizeOfMask HR xs)
    (left : miss xs PT HT ≤ k + z) (right : miss xs HR PR ≤ k + dualZ)
    (lt : miss xs HT G ≤ other) (rt : miss xs HR G ≤ k) :
    miss xs (join PT PR) G ≤ 3*k + other + z + dualZ := by
  suffices ∀ ys, miss ys (join PT PR) G + sizeOfMask HR ys ≤
      miss ys PT HT + miss ys HR PR + miss ys HT G + miss ys HR G +
      sizeOfMask PR ys by have := this xs; omega
  intro ys
  induction ys with
  | nil => simp [miss,sizeOfMask,tally]
  | cons x t ih =>
    simp only [miss,sizeOfMask,tally,join] at ih ⊢
    grind

/-- Expectations scaled by any common denominator. At equality the
two squares can consume the entire parent budget. -/
theorem budget (n k rev z dualZ worst cut finalCost : Nat)
    (symm : rev = k) (a : z ≤ 2*k) (b : dualZ ≤ 2*k)
    (price : worst ≤ 3*k + rev + z + dualZ)
    (first : 9*cut ≤ n + 288*k)
    (second : 9*finalCost ≤ 4*n + 126*worst) :
    worst ≤ 8*k ∧ 9*(cut + finalCost) ≤ 5*n + 1296*k := by omega

end
end LinearMatroid.ReleaseContext
