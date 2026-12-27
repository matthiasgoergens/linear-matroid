import LinearMatroid.RetireCut

/-! Counting local replacement arcs, auditing an ignored prefix and
bounding the sum of recursive instance sizes. Positions start at zero. -/
namespace LinearMatroid.DepthScan

abbrev Arc := Nat × Nat

def load (a : List Arc) (g : Nat) :=
  (a.filter fun p => decide (p.1 < g ∧ g ≤ p.2)).length

/-- The child's witness may be moved to the right of all old labels. -/
theorem advance (a b : List Arc) (i g k : Nat)
    (fresh : ∀ p ∈ b, i ≤ p.2) (hit : k ≤ load b g) :
    ∃ h, i ≤ h ∧ k ≤ load (a ++ b) h := by
  refine ⟨max i g, by omega, ?_⟩
  have mono : load b g ≤ load b (max i g) := by
    clear hit
    induction b with
    | nil => exact Nat.le_refl _
    | cons p b ih =>
      have hp := fresh p (by simp)
      specialize ih (fun q h => fresh q (by simp [h]))
      simp only [load,List.filter_cons,decide_eq_true_eq] at *
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
  simp only [load,List.filter_append,List.length_append] at *
  omega

/-- A first missed victim crosses an already saturated cut. -/
theorem audit (a : List Arc) (s k victim x : Nat) (sat : load a s = k)
    (miss : victim < s) (old : s ≤ x) :
    load (a ++ [(victim,x)]) s = k+1 := by
  simp [load,List.filter_append,miss,old] at *
  exact sat

/-- Geometric trials start with an old-label count plus one.
The final nominal width w has total nominal width 2*w-1. -/
inductive Trials (old : Nat) : Nat → Nat → Prop
  | first : Trials old (old+1) (old+(old+1))
  | double {w cost} : Trials old w cost → Trials old (2*w) (cost+(old+2*w))

theorem trialSum {old w cost : Nat} (h : Trials old w cost) :
    old < w ∧ cost + 2 ≤ 4*w := by
  induction h <;> omega

theorem trialCost {old w cost g : Nat} (h : Trials old w cost) (pos : 0 < g)
    (reached : w = old+1 ∨ w < 2*g) : cost ≤ 4*old + 8*g := by
  have := trialSum h
  omega

/-- s is the first eligible position and i is the next arrival.
A last trial may extend beyond the parent's first overflow. -/
inductive Schedule (n : Nat) : Nat → Nat → Nat → Prop
  | stop {s i g c} : s ≤ i → i + g ≤ n → c ≤ 4*(i-s)+8*g → Schedule n s i c
  | step {s i g t c tail} : s ≤ i → i ≤ t → c ≤ 4*(i-s)+8*g →
      Schedule n t (i+g) tail → Schedule n s i (c+tail)

theorem scheduleCost {n s i c : Nat} (h : Schedule n s i c) :
    i ≤ n ∧ c ≤ 4*(n-s)+8*(n-i) := by
  induction h <;> omega

/-- Rate in units of a linear set-maxima batch. -/
theorem rate (k size children cost : Nat) (mass : children ≤ 12*size)
    (bill : cost ≤ size + 13^k * children) :
    cost ≤ 13^(k+1)*size := by
  have h := Nat.mul_le_mul_left (13^k) mass
  have p := Nat.mul_le_mul_right size (show 1 ≤ 13^k from Nat.one_le_pow k 13 (by decide))
  rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]
  rw [Nat.mul_left_comm] at h
  omega

end LinearMatroid.DepthScan
