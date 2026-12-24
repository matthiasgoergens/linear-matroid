import LinearMatroid.FlatPacking

/-! Two unavoidable minors of a long sequence of rank-one pairs. -/
namespace LinearMatroid.PairStair
open Freeze FlatPacking
variable {α : Type}

/-- In the tail projection the rank of the first i batches is f i.
If the tail fails to span h dimensions, one whole batch adds nothing. -/
theorem flatBatch (f : Nat → Nat) (h : Nat) (small : f h < h)
    (up : ∀ i, i < h → f i ≤ f (i+1)) :
    ∃ i, i < h ∧ f i = f (i+1) := by
  apply Classical.byContradiction
  intro no
  have aux (k : Nat) (le : k ≤ h) : k ≤ f k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have a := ih (by omega)
      have b := up k (by omega)
      have c : f k ≠ f (k+1) := fun e => no ⟨k, by omega, e⟩
      omega
  have := aux h (by omega)
  omega

/-- S is the segment before the flat batch R, B its chosen basis.
Here q counts pairs in S, and f,g are the projected ranks at the
start and end of the batch. Recover the hypotheses of the rank split. -/
theorem splitBatch (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P T : Nat → Mask α) (h : Nat) (S B R : Mask α)
    (step : ∀ i, i < h → P (i+1) = join (P i) (T i))
    (incl : ∀ i, i ≤ h → Sub (P i) (P h))
    (br : Sub B R) (q k f g : Nat) (low : f < h) (same : f = g)
    (left : inc M (P h) S = q)
    (size : M.r S = q + f)
    (start : M.r (join S B) = q + k + f)
    (stop : M.r (join S R) = q + k + g)
    (tail : inc M (join S (P h)) B = k) :
    ∃ i, i < h ∧ ∀ Y Z, Sub Y (T i) → Sub Z R →
      inc M (join S (P i)) (join Y Z) =
        inc M (P i) Y + inc M (join S (P h)) Z := by
  refine pack M xs full P T h S B R step incl ?_ br ?_ ?_
  · have a := falling M xs full (A := fun _ => False) (B := P 0)
      (fun _ h => False.elim h) S
    have e : join (fun _ => False) S = S := by funext x; simp [join]
    rw [left]
    unfold inc at a ⊢
    rw [e, M.zero] at a
    omega
  · omega
  · rw [tail]
    unfold inc
    omega

/-- Once a projected label escapes every old hyperplane, each
independent set A of size less than h can be augmented by both labels.
H is any independent extension of A to size h-1. -/
theorem double (M : Rank α) (A H : Mask α) (a b : α)
    (sub : Sub A H)
    (outside : M.r A < M.r (add a A))
    (escape : M.r (add a H) < M.r (add b (add a H))) :
    M.r (add b (add a A)) = M.r A + 2 := by
  have p := Rank.smaller (M := M) (A := add a A)
    (fun x e => Or.imp id (sub x) e) escape
  have := M.step a A
  have := M.step b (add a A)
  omega

/-- A staircase with one pair per original label encodes a prefix
quota path. New pairs at a flat step contribute a contracted element. -/
theorem encode (old used chosen i : Nat) (account : old + used = i) :
    chosen + used ≤ i ↔ chosen ≤ old := by omega

end LinearMatroid.PairStair
