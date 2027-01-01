import LinearMatroid.Cover

/-! A dense restriction gives globally correct loser reports. Otherwise
bound erroneous reports in a cheap sample by nullity and a position tail. -/
namespace LinearMatroid.FirstBatch
open Classical
noncomputable section
variable {α : Type}

theorem loses (M : Rank α) (A : Mask α) (x : α) (xs : List α)
    (mem : A x) (no : ¬takeItem M A x xs) :
    ¬takeItem M (fun _ => True) x xs :=
  fun h => no (restrict_take (fun _ _ => trivial) mem h)

theorem rejected (M : Rank α) (A : Mask α) (xs : List α) :
    tally (fun x t => A x ∧ ¬takeItem M A x t) xs + M.r (seen A xs) =
    sizeOfMask A xs := by
  rw [← greedy_rank]
  unfold sizeOfMask
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : takeItem M A x xs → A x := fun a => a.1
    simp only [tally]
    split <;> split <;> split <;> grind

/-- A cheaper suffix is a prefix in greedy processing order. -/
theorem early (M : Rank α) (xs : List α) (s : Nat)
    (small : xs.length ≤ M.r (seen (fun _ => True) xs) + s) :
    tally (fun x t => ¬takeItem M (fun _ => True) x t) xs ≤ s := by
  have h := rejected M (fun _ => True) xs
  have len (ys : List α) : sizeOfMask (fun _ => True) ys = ys.length := by
    unfold sizeOfMask
    induction ys <;> simp_all [tally,Nat.add_comm]
  rw [len] at h
  simp only [true_and] at h
  omega

/-- Summed positions over equiprobable samples. All gaps, including
the terminal gap, have the same total mass. -/
theorem position (n k m s count gap total late : Nat)
    (gaps : (k+1)*gap + count*k = count*n)
    (pos : total = s*(count+gap))
    (tail : (m+1)*late ≤ total) :
    (k+1)*(m+1)*late ≤ s*count*(n+1) := by
  have := Nat.mul_le_mul_left (k+1) tail
  rw [Nat.mul_assoc (k+1)]
  apply Nat.le_trans this
  rw [pos]
  have eq : (k+1)*(count+gap) = count*(n+1) := by grind
  rw [Nat.mul_left_comm, eq, Nat.mul_assoc]
  exact Nat.le_refl _

/-- k is ceil(sqrt(ns)). Two independent charges in the sense of
accounting; probabilistic independence is unnecessary. -/
theorem risk (a n k m s count late touched errors : Nat)
    (positive : 0 < n) (sk : s ≤ k) (root : n*s ≤ k*k)
    (wide : 2*a*k ≤ m) (rounding : k*k ≤ 4*n*s)
    (d : Nat) (sparse : 8*a*d ≤ k)
    (hits : n*touched ≤ count*k*d)
    (tail : (k+1)*(m+1)*late ≤ s*count*(n+1))
    (loss : errors ≤ touched + s*late) :
    a*errors ≤ count*s := by
  have h1 : 2*a*touched ≤ count*s := by
    have := Nat.mul_le_mul_left (2*a) hits
    have := Nat.mul_le_mul_left (count*k) sparse
    have := Nat.mul_le_mul_left count rounding
    apply Nat.le_of_mul_le_mul_left _ positive
    grind
  have h2 : 2*a*late ≤ count := by
    have big : 2*a*s*(n+1) ≤ (k+1)*(m+1) := by
      have := Nat.mul_le_mul_left (2*a) root
      have := Nat.mul_le_mul_left (k+1) wide
      have := Nat.mul_le_mul_left (2*a) sk
      grind
    have := Nat.mul_le_mul_left (2*a) tail
    have := Nat.mul_le_mul_right late big
    by_cases z : s = 0
    · subst s; simp at tail; grind
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s*(n+1) by exact Nat.mul_pos (by omega) (by omega))
    grind
  have := Nat.mul_le_mul_left a loss
  have := Nat.mul_le_mul_left s h2
  grind

end
end LinearMatroid.FirstBatch

namespace LinearMatroid.FirstBatch

/-- Follow one of the two price intervals. The two nullities
add since the second interval contracts the first. -/
theorem halve (l r x y b : Nat) (dense : l+r ≤ b*(x+y)) :
    l ≤ b*x ∨ r ≤ b*y := by
  rw [Nat.mul_add] at dense
  omega

theorem stop (m b s d : Nat) (size : b*s ≤ m) (dense : m ≤ b*d)
    (pos : 0 < b) : s ≤ d :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans size dense) pos

/-- Scale b = 64a². If the proposed window exhausts the
ground set, it already fits in the terminal size bound. -/
theorem small (n k s a : Nat) (pos : 0 < n) (h : n ≤ 8*a*k)
    (rounding : k*k ≤ 4*n*s) : n ≤ 256*a*a*s := by
  have := Nat.mul_le_mul h h
  have := Nat.mul_le_mul_left (64*a*a) rounding
  apply Nat.le_of_mul_le_mul_left _ pos
  grind

theorem large (n k s a : Nat) (pos : 0 < k) (h : 8*a*k < n)
    (root : n*s ≤ k*k) : 64*a*a*s ≤ 8*a*k := by
  have := Nat.mul_le_mul_right s (Nat.le_of_lt h)
  have : 8*a*s ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ pos
    grind
  have := Nat.mul_le_mul_left (8*a) this
  grind

end LinearMatroid.FirstBatch
