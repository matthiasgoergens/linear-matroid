import LinearMatroid.MaskLayers

/-! Local cut stability controls two multiway rank excesses. -/
namespace LinearMatroid.CutDecay
open Freeze MaskLayers
variable {α : Type}

/-- The dual of deletion and the contraction each have an excess
of total block rank over joint rank. Together they cost at most k.
Rows record (primal rank after contraction, dual rank after deletion,
block size). -/
theorem budget (rows : List (Nat × Nat × Nat)) (r u k : Nat)
    (stable : ∀ a ∈ rows, a.1 + a.2.1 ≤ a.2.2)
    (gap : (rows.map fun a => a.2.2).sum = r + u + k)
    (primal : r ≤ (rows.map Prod.fst).sum)
    (dual : u ≤ (rows.map fun a => a.2.1).sum) :
    ((rows.map Prod.fst).sum - r) + ((rows.map fun a => a.2.1).sum - u) ≤ k := by
  have h : (rows.map Prod.fst).sum + (rows.map fun a => a.2.1).sum ≤
      (rows.map fun a => a.2.2).sum := by
    clear gap primal dual
    induction rows with
    | nil => simp
    | cons a xs ih =>
      have := stable a (by simp)
      have := ih (fun b hb => stable b (by simp [hb]))
      simp only [List.map_cons,List.sum_cons]
      omega
  omega

/-- Rank of a union is at most the sum of the individual ranks. -/
def union : List (Mask α) → Mask α
  | [] => fun _ => False
  | A::xs => join A (union xs)

theorem cover (r : Mask α → Nat) (sub : Submod r)
    (empty : r (fun _ => False) = 0) (xs : List (Mask α)) :
    r (union xs) ≤ load r xs := by
  induction xs with
  | nil => simp [union,empty,load]
  | cons A xs ih =>
    have := sub A (union xs)
    simp only [union,load,List.map_cons,List.sum_cons] at *
    omega

theorem permSum (xs ys : List Nat) (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

/-- Two potentially different cuts. Each pair of lists partitions
the same block list, so the sum of individual ranks is unchanged. -/
theorem twoCuts (r u : Mask α → Nat) (sr : Submod r) (su : Submod u)
    (zr : r (fun _ => False) = 0) (zu : u (fun _ => False) = 0)
    (xs a b c d : List (Mask α)) (ab : (a ++ b).Perm xs)
    (cd : (c ++ d).Perm xs) (k : Nat)
    (bound : load r xs + load u xs ≤ r (union xs) + u (union xs) + k) :
    r (union a) + r (union b) + u (union c) + u (union d) ≤
      r (union xs) + u (union xs) + k := by
  have p := permSum _ _ (ab.map r)
  have q := permSum _ _ (cd.map u)
  have := cover r sr zr a
  have := cover r sr zr b
  have := cover u su zu c
  have := cover u su zu d
  simp only [List.map_append,List.sum_append,load] at *
  omega

/-- For opposite sides combine a cut through each into a diagonal
cut. a,b partition T, x,y partition R, ra,rb include R.
The two lower bounds on diagonal ranks are diminishing returns. -/
theorem diagonal (r e k ra rb x y ax byRank c d : Nat)
    (one : ra + x ≤ ax + r) (two : rb + y ≤ byRank + r)
    (maximal : ax + byRank ≤ e + k)
    (con : ra + rb = r + e + c) (del : x + y = r + d) :
    c+d ≤ k := by omega

theorem common (a b c d k : Nat) (ac : a+c ≤ k) (bd : b+d ≤ k)
    (ad : a+d ≤ k) (bc : b+c ≤ k) :
    max a b + max c d ≤ k ∧ 2 * min (max a b) (max c d) ≤ k := by omega

theorem halve (a b k : Nat) (bound : a+b ≤ k) : 2 * min a b ≤ k := by omega

/-- Sum of integer harmonic charges, ignoring all zero terms. -/
def bill (b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bill b i + b / (i+1)

theorem truncate (b i : Nat) : bill b i = bill b (min b i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases h : b ≤ i
    · rw [Nat.min_eq_left (by omega : b ≤ i+1), bill, ih,
        Nat.min_eq_left h, Nat.div_eq_of_lt (by omega : b < i+1), Nat.add_zero]
    · rw [Nat.min_eq_right (by omega : i+1 ≤ b)]

/-- At a step with i+1 bits the minimum combined movement costs at
most floor(b/(i+1)), even if the two bases disagree on all labels. -/
theorem charge (b i step rest : Nat) (small : step*(i+1) ≤ b)
    (tail : rest ≤ bill b i) : step + rest ≤ bill b (i+1) := by
  have := (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mpr small
  rw [bill]
  omega

/-- Once the remaining value is small, remove at most that value
in cells per round and sum the geometric tail. -/
theorem tail (ks : List Nat) (k : Nat)
    (dec : List.Pairwise (fun x y => 2*y ≤ x) (k::ks)) :
    (k::ks).sum ≤ 2*k := by
  induction ks generalizing k with
  | nil => simp; omega
  | cons a xs ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp dec
    have := h a (by simp)
    have := ih a t
    rw [List.sum_cons]
    omega

end LinearMatroid.CutDecay
