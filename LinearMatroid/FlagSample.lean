import Std

/-! Integer arithmetic of the variable-density sweep, the partition
description and the charge for intersections hit by a sorted sample.
Prices in the first two lemmas are scaled to a common denominator. -/
namespace LinearMatroid.FlagSample

/-- Merging by increasing fraction charges the smaller price first.
Even an arbitrary interleaving cannot exceed the larger price. -/
theorem budgets (rank h p q low high cut : Nat)
    (sum : low + high = p + q)
    (hp : p ≤ rank + h) (hq : q ≤ rank + h)
    (merge : rank ≤ low + 2*h)
    (sweep : rank + cut ≤ high + 2*h) :
    high - low ≤ 6*h ∧ cut ≤ 6*h := by omega

/-- Label price t/d, n labels and a desired wins. The slice adds at
most u new ranks after s of its labels have already appeared. -/
theorem localBill (n s a u e t d : Nat) (le : s ≤ n)
    (price : t*n = d*a) (ht : t ≤ d) (hu : u ≤ a-s+e) :
    d*u + min t (d-t) * min s (n-s) ≤ t*(n-s) + d*e := by
  have z := Nat.mul_le_mul_left d hu
  rw [Nat.mul_add] at z
  by_cases h : s ≤ a
  · have m := Nat.mul_le_mul (Nat.min_le_right t (d-t)) (Nat.min_le_left s (n-s))
    rw [Nat.sub_mul] at m
    rw [Nat.mul_sub] at z
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_right s ht
    have := Nat.mul_le_mul_left t le
    have := Nat.mul_le_mul_left d h
    omega
  · have m := Nat.mul_le_mul (Nat.min_le_left t (d-t)) (Nat.min_le_right s (n-s))
    rw [show a-s = 0 by omega, Nat.mul_zero] at z
    omega

/-- A tight subset must be small or have small complement.
The errors of both the unweighted rank and the price adjustment
are included in k. -/
theorem tight (n s a t d k : Nat) (price : t*n = d*a)
    (_le : s ≤ n) (_ht : t ≤ d) (eq : d * min s a ≤ t*s+k) :
    min t (d-t) * min s (n-s) ≤ k := by
  by_cases h : s ≤ a
  · rw [Nat.min_eq_left h] at eq
    have m := Nat.mul_le_mul (Nat.min_le_right t (d-t)) (Nat.min_le_left s (n-s))
    rw [Nat.sub_mul] at m
    omega
  · rw [Nat.min_eq_right (by omega : a ≤ s)] at eq
    have m := Nat.mul_le_mul (Nat.min_le_left t (d-t)) (Nat.min_le_right s (n-s))
    rw [Nat.mul_sub] at m
    omega

/-- A chain with these tight-set sizes has few strict jumps. -/
theorem chainSize (xs : List Nat) (n k : Nat) (nd : xs.Nodup)
    (ends : ∀ s ∈ xs, s ≤ n ∧ min s (n-s) ≤ k) :
    xs.length ≤ 2*k+2 := by
  let ys := List.range (k+1) ++ (List.range (k+1)).map (fun j => n-j)
  have h : xs ⊆ ys := by
    intro s hs
    obtain ⟨le,b⟩ := ends s hs
    by_cases e : s ≤ k
    · exact List.mem_append_left _ (List.mem_range.mpr (by omega))
    · exact List.mem_append_right _ (List.mem_map.mpr
        ⟨n-s,List.mem_range.mpr (by omega),by omega⟩)
  have := List.Nodup.length_le_of_subset nd h
  simp only [ys,List.length_append,List.length_map,List.length_range] at this
  omega

/-- Potential for sampled intersections of a single block. -/
def credit (n k s : Nat) := min k s + (s-(n-k)) + (if k < s then 2*k else 0)

theorem step (n k a b : Nat) (ab : a ≤ b) (bn : b ≤ n)
    (lo : min a (n-a) ≤ k) (hi : min b (n-b) ≤ k) :
    credit n k a + min (b-a) (n-(b-a)) ≤ credit n k b := by
  unfold credit
  split <;> split <;> omega

/-- Sweep the touched cells, skipping gaps. Each touched cell has
both endpoints available as candidate cuts. -/
inductive Cells (n k : Nat) : Nat → Nat → Prop
  | empty : Cells n k 0 0
  | push {prev a b bill : Nat} (t : Cells n k prev bill)
      (gap : prev ≤ a) (ab : a ≤ b) (bn : b ≤ n)
      (lo : min a (n-a) ≤ k) (hi : min b (n-b) ≤ k) :
      Cells n k b (bill + min (b-a) (n-(b-a)))

theorem account {n k s bill : Nat} (h : Cells n k s bill) :
    s ≤ n ∧ bill ≤ credit n k s := by
  induction h with
  | empty => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | @push prev a b c _ gap ab bn lo hi ih =>
    have m : credit n k prev ≤ credit n k a := by
      unfold credit; split <;> split <;> omega
    have := step n k a b ab bn lo hi
    exact ⟨bn, by omega⟩

theorem touched {n k s bill : Nat} (h : Cells n k s bill) : bill ≤ 4*k := by
  obtain ⟨a,b⟩ := account h
  unfold credit at b
  split at b <;> omega

end LinearMatroid.FlagSample
