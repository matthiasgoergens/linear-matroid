import LinearMatroid.ChainProbe
import LinearMatroid.ImprovingCuts
import LinearMatroid.SquareRepair

/-! Oracle volume after removing a sorted part. -/
namespace LinearMatroid.SortedMinor
open Classical LocalOrder ImprovingCuts
noncomputable section
variable {α : Type}

/-- Two scans leave at most one unresolved chain label per external label. -/
theorem trim (M : Rank α) (C : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => upper M C x t ∧ ¬lower M C x t) xs ≤
      sizeOfMask (fun x => ¬ C x) xs := by
  let U := fun x => ¬ C x
  have cap (ys : List α) : tally (takeItem M U) ys ≤ sizeOfMask U ys := by
    unfold sizeOfMask
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have h : takeItem M U x t → U x := fun a => a.1
      simp only [tally]; grind
  have bound := cap xs
  rw [greedy_rank, show seen U xs = U by funext x; simp [seen,full]] at bound
  have inc := total M C allItems xs
  rw [show pool C allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at inc
  have eq := width M C xs full
  change _ + M.r allItems = M.r C + M.r U at eq
  change _ ≤ sizeOfMask U xs
  omega

/-- The known chain cannot contribute both endpoints of a reversal.
Each changed chain label is charged to a distinct unresolved outside row.
The forecast comes from a feasible completion, so its frozen extension
has the full rank. -/
theorem predict {β : Type} [DecidableEq β]
    (M : Rank α) (G F C : Mask α) (xs : List α)
    (same : sizeOfMask G xs = sizeOfMask F xs)
    (greedy : ∀ x t, (∃ l, xs = l ++ x::t) → (G x ↔ takeItem M allItems x t))
    (forced : ∀ x t, (∃ l, xs = l ++ x::t) → ¬ C x → F x →
      pick M (fun y => C y ∧ F y) (fun y => ¬ C y) x t)
    (rank : tally (takeItem M (fun y => ¬ C y ∨ F y)) xs ≤ sizeOfMask G xs)
    {b u d : Nat} {a : β} {menu final : List β}
    (tr : ChainProbe.Trace b a menu u d final) (mem : a ∈ menu)
    (count : menu.length ≤ 2^xs.length) (small : xs.length ≤ 2*u)
    (matched : sizeOfMask (fun x => C x ∧ diff G F x) xs ≤ d) :
    b * sizeOfMask (diff G F) xs ≤ 6*u := by
  have h := fixed M G F C xs same greedy forced rank
  have g := Nat.mul_le_mul_left b (Nat.le_trans h (Nat.mul_le_mul_left 2 matched))
  rw [Nat.mul_left_comm b 2] at g
  have := ChainProbe.errors tr mem count
  omega

/-- All counts scaled to a common denominator for expected sizes.
Using 1/(8D) in one repair square leaves at most u/D extra oracle work. -/
theorem volume (D u n s a b v w y z m : Nat)
    (small : n ≤ 2*u) (accuracy : 192*D*D*(a+b) ≤ 6*u)
    (sampling : 4*(2*D)*s ≤ n)
    (rows : v ≤ 4*(2*D)*b) (cols : w ≤ 4*(2*D)*a)
    (lastRows : y ≤ 4*(2*D)*b) (lastCols : z ≤ 4*(2*D)*a)
    (live : m ≤ 2*s+v+w+y+z) :
    D*(u+m) ≤ (D+1)*u := by
  have h := SquareRepair.size (2*D) n s a b v w y z m sampling rows cols lastRows lastCols live
  rw [show 16*(2*D)*(2*D) = 64*D*D by
    rw [Nat.mul_mul_mul_comm 16 (2*D) 2 D, ← Nat.mul_assoc (16*2) (2*D), ← Nat.mul_assoc (16*2) 2]] at h
  rw [← Nat.mul_assoc 2 2] at h
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  simp only [Nat.mul_assoc] at h accuracy
  omega

end
end LinearMatroid.SortedMinor
