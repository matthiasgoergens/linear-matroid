import LinearMatroid.ShuffleGame

/-! Arithmetic and parity concentration after conditioning on the transcript.
The product bound in ShuffleGame is also used for the bad transcript tail. -/
namespace LinearMatroid.ParityGroups
open ShuffleGame

/-- A posterior outside [1/25,24/25] costs squared movement. -/
theorem movement (p q : Rat) (old : 2/25 ≤ p ∧ p ≤ 23/25)
    (bad : q < 1/25 ∨ 24/25 < q) : 1/625 ≤ (p-q)*(p-q) := by
  rcases bad with h|h
  · have := Rat.mul_nonneg (show 0 ≤ (p-q)-1/25 by grind)
      (show 0 ≤ (p-q)+1/25 by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ (q-p)-1/25 by grind)
      (show 0 ≤ (q-p)+1/25 by grind)
    grind

/-- Groups with no large disjoint collection are covered by the two
exceptional sets. Here a and b are their total sizes. -/
theorem uncovered (n g t a b bad d : Nat) (enough : n ≤ 2*g*t)
    (cover : bad*t ≤ a+b) (small : 4*d*(a+b) ≤ n)
    (pos : 0 < t) : 2*d*bad ≤ g := by
  have := Nat.mul_le_mul_left (4*d) cover
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*t by omega)
  grind

/-- Tossing a private coin with probability p flips the parity. -/
def odd : List Rat → Rat
  | [] => 0
  | p::ps => p*(1-odd ps) + (1-p)*odd ps

theorem factor (ps : List Rat) :
    1-2*odd ps = prod (fun p => 1-2*p) ps := by
  induction ps with
  | nil => simp [odd,prod]; grind
  | cons p ps ih =>
    rw [odd,prod,← ih]
    grind

def bound : Nat → Rat
  | 0 => 1
  | n+1 => (23/25)*bound n

theorem decay (ps : List Rat) (range : ∀ p ∈ ps, 1/25 ≤ p ∧ p ≤ 24/25) :
    -bound ps.length ≤ 1-2*odd ps ∧ 1-2*odd ps ≤ bound ps.length := by
  simp only [factor]
  induction ps with
  | nil => simp [prod,bound]; grind
  | cons p ps ih =>
    have a := range p (by simp)
    specialize ih (fun q h => range q (by simp [h]))
    rw [prod,List.length_cons,bound]
    let v := prod (fun p => 1-2*p) ps
    change -bound ps.length ≤ v ∧ v ≤ bound ps.length at ih
    have h1 : -(23/25) ≤ 1-2*p := by grind
    have h2 : 1-2*p ≤ 23/25 := by grind
    by_cases s : 0 ≤ v
    · have := Rat.mul_le_mul_of_nonneg_right h1 s
      have := Rat.mul_le_mul_of_nonneg_right h2 s
      grind
    · have nn : 0 ≤ -v := by grind
      have := Rat.mul_le_mul_of_nonneg_right h1 nn
      have := Rat.mul_le_mul_of_nonneg_right h2 nn
      grind

/-- Even after the outside parities are fixed either point mass
is bounded. -/
theorem point (ps : List Rat) (range : ∀ p ∈ ps, 1/25 ≤ p ∧ p ≤ 24/25) :
    2*odd ps ≤ 1+bound ps.length ∧ 2*(1-odd ps) ≤ 1+bound ps.length := by
  have := decay ps range
  grind

end LinearMatroid.ParityGroups
