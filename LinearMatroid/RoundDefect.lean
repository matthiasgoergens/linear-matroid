import LinearMatroid.PrefixRows

/-! Charge a quotient's lost rank once over an entire nomination round. -/
namespace LinearMatroid.RoundDefect
open HiddenFrame PrefixRows
open Freeze (join)
variable {α : Type}

/-- Adding x to the base of a group, before measuring its rank, costs
at most one. Equal prefix gains allow the test in the original coordinates. -/
theorem groupLower (M : Rank α) (P A T : Mask α) (x : α) (s : Nat)
    (free : gain M P A + s ≤ gain M P T)
    (mono : ∀ X Y : Mask α, Sub X Y → M.r X ≤ M.r Y) :
    M.r (join (add x P) A) + s ≤ M.r (join (add x P) T) + 1 := by
  have comm (Y : Mask α) : join (add x P) Y = add x (join P Y) := by
    funext z; simp [join, add, or_assoc]
  rw [comm, comm]
  have := mono P (join P T) (fun _ u => Or.inl u)
  have := M.step x (join P A)
  have := M.step x (join P T)
  unfold gain at free
  omega

/-- Every member of the group is redundant after the winning label.
The quotient inherits this even if that label no longer wins there. -/
theorem redundant (M N : Rank α) (P T : Mask α) (x b : α)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (dep : Sp M (join P T) x)
    (essential : ¬ Sp M (join P (dropRow T b)) x) :
    Sp N (join (add x P) (dropRow T b)) b := by
  apply quot
  rw [show join (add x P) (dropRow T b) = add x (join P (dropRow T b)) by
    funext z; simp [join,add,or_assoc]]
  exact exch (up dep (by unfold Sub join add dropRow; grind)) essential

/-- The group sizes may be arbitrary. The intervals [Xᵢ,Yᵢ] in the
subset lattice form a chain. The quotient has cyclic density at least
d/(d-1) on each group. -/
theorem excess (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (X Y : Nat → Mask α) (s : Nat → Nat) (d k : Nat)
    (inside : ∀ i < k, Sub (X i) (Y i))
    (next : ∀ i, i+1 < k → Sub (Y i) (X (i+1)))
    (lower : ∀ i < k, M.r (X i) + s i ≤ M.r (Y i) + 1)
    (upper : ∀ i < k, d * N.r (Y i) + s i ≤ d * N.r (X i) + d * s i)
    (E : Mask α) (top : ∀ x, E x) :
    (((List.range k).map fun i => s i - d).sum) + d * N.r E ≤ d * M.r E := by
  have mon {U V : Mask α} (sub : Sub U V) :
      d * M.r U + d * N.r V ≤ d * M.r V + d * N.r U := by
    simpa only [Nat.mul_add] using
      Nat.mul_le_mul_left d (monotone M N xs full quot sub)
  have aux (j : Nat) (le : j ≤ k) (Z : Mask α)
      (endp : ∀ i, i+1 = j → Sub (Y i) Z) :
      ((List.range j).map fun i => s i - d).sum + d * N.r Z ≤ d * M.r Z := by
    induction j generalizing Z with
    | zero =>
      have h := mon (U := fun _ => False) (V := Z) (fun _ h => h.elim)
      simpa [M.zero,N.zero] using h
    | succ i ih =>
      have prev := ih (by omega) (X i) (by
        intro a eq; rw [← eq]; exact next a (by omega))
      have a := mon (inside i le)
      have b := mon (endp i rfl)
      have c := Nat.mul_le_mul_left d (lower i le)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at c
      have := upper i le
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  exact aux k (Nat.le_refl _) E (fun _ _ x _ => top x)

/-- Stop as soon as a round settles less than a 1/(2d) fraction. -/
theorem stop (n wins d h : Nat) (bill : n ≤ d*wins + d*h)
    (slow : 2*(d*wins) < n) : n < 2*(d*h) := by omega

end LinearMatroid.RoundDefect

namespace LinearMatroid.RoundDefect
variable {α : Type}

/-- One circuit per label outside the basis. They may overlap. -/
theorem coverBound (g : List α) (cs : List (List α)) (d lo hi : Nat)
    (nd : g.Nodup) (covered : g ⊆ cs.flatten)
    (count : cs.length + hi = g.length + lo)
    (short : ∀ c ∈ cs, c.length ≤ d) :
    d * hi + g.length ≤ d * lo + d * g.length := by
  have size (l : List (List α)) (h : ∀ c ∈ l, c.length ≤ d) :
      l.flatten.length ≤ d * l.length := by
    induction l with
    | nil => simp
    | cons c t ih =>
      have a := h c (by simp)
      have b := ih (fun e u => h e (by simp [u]))
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have := size cs short
  have := nd.length_le_of_subset covered
  have e := congrArg (fun x => d*x) count
  simp only [Nat.mul_add] at e
  omega

end LinearMatroid.RoundDefect
