import LinearMatroid.ForestRadius

/-! Local Cartesian search on cells of integer mass. Token numbers start
at one. The bounds below use divisibility only, so they also apply when
an entire cell of many tokens is removed at a split. -/
namespace LinearMatroid.PriorityRadius

/-- An interval of d consecutive token numbers contains a multiple of d. -/
theorem multiple (a b d : Nat) (pos : 0 < d) (wide : a + d ≤ b) :
    ∃ j, a < d*j ∧ d*j ≤ b := by
  refine ⟨a/d+1, ?_⟩
  have h := Nat.mod_add_div a d
  have h' := Nat.mod_lt a pos
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A maximum-level token in (a,b] leaves fewer than d tokens
on either side when d is its largest power of two. -/
theorem side (a b d j : Nat) (pos : 0 < d)
    (left : a < d*j) (right : d*j ≤ b)
    (top : ∀ k, a < 2*d*k → b < 2*d*k) :
    d*j ≤ a+d ∧ b < d*j+d := by
  have ev : j ≠ 2*(j/2) := by
    intro h
    have eq : 2*d*(j/2) = d*j := by
      rw [Nat.mul_comm 2, Nat.mul_assoc, ← h]
    specialize top (j/2)
    omega
  have odd : j = 2*(j/2)+1 := by omega
  have e : d*j = 2*d*(j/2)+d := by
    calc
      d*j = d*(2*(j/2)+1) := congrArg (d*·) odd
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2]
  have lo := top (j/2)
  have hi := top (j/2+1)
  rw [Nat.mul_add, Nat.mul_one] at hi
  omega

/-- Two distinct selected tokens at levels at least d are at least d apart. -/
theorem spacing (a b d i j : Nat) (lo : a < d*i) (hi : d*j ≤ b)
    (lt : i < j) : a+d < b := by
  have h := Nat.mul_le_mul_left d lt
  rw [Nat.mul_succ] at h
  omega

/-- The second split has scale strictly below the initial mass.
Every further split at least halves that scale. -/
theorem decay (mass : Nat) (s : Nat → Nat)
    (second : s 0 < mass) (halve : ∀ i, 2*s (i+1) ≤ s i)
    (k b : Nat) (small : b ≤ s k) : 2^k*b < mass := by
  induction k generalizing b with
  | zero => simp; omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact ih _ (Nat.le_trans (Nat.mul_le_mul_left _ small) (halve k))

/-- Measure contraction along a walk. Zero-mass intervals may persist. -/
theorem along {α : Type} (E : α → α → Prop) (K : Nat)
    (mass : Nat → α → Nat)
    (step : ∀ j x y, E x y → K * mass (j+1) x ≤ mass j y)
    {k x y} (w : BracketRadius.Walk E k x y) :
    K^k * mass k x ≤ mass 0 y := by
  induction w with
  | nil => simp
  | @step k x y z e rest ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (step k x y e)) ih

/-- Every pair with a crowdedness bound must touch the exception set.
Disjointness lets us count each marked label at most once. -/
theorem charge {α : Type} [DecidableEq α] (bad : List α)
    (pairs : List (α × α)) (K : Nat) (outer inner : α → Nat)
    (unitMass : ∀ e ∈ pairs, 1 ≤ inner e.2)
    (sparse : ∀ e ∈ pairs, outer e.1 ≤ K)
    (shrink : ∀ e ∈ pairs, e.1 ∉ bad → e.2 ∉ bad →
      K * inner e.2 < outer e.1)
    (distinct : (pairs.flatMap fun e => [e.1,e.2]).Nodup) :
    pairs.length ≤ bad.length := by
  let pick := fun e : α × α => if e.1 ∈ bad then e.1 else e.2
  have sub : pairs.map pick ⊆ bad := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    unfold pick
    split
    · assumption
    · rename_i h
      apply Classical.byContradiction
      intro h'
      have h₁ := Nat.mul_le_mul_left K (unitMass e he)
      have h₂ := shrink e he h h'
      have h₃ := sparse e he
      rw [Nat.mul_one] at h₁
      omega
  have mono : ∀ ps : List (α × α),
      (ps.map pick).Sublist (ps.flatMap fun e => [e.1,e.2]) := by
    intro ps
    induction ps with
    | nil => exact .slnil
    | cons e ps ih =>
      simp only [List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append]
      by_cases h : e.1 ∈ bad
      · rw [show pick e = e.1 by simp [pick,h]]
        exact .cons_cons _ (.cons _ ih)
      · rw [show pick e = e.2 by simp [pick,h]]
        exact .cons _ (.cons_cons _ ih)
  simpa using List.Nodup.length_le_of_subset (distinct.sublist (mono pairs)) sub

end LinearMatroid.PriorityRadius
