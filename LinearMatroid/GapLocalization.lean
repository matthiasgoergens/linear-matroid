import LinearMatroid.SparseScopes

/-! Localising unresolved directions using a final pair of boundary
probes, and charging large buckets to sampled exceptions or failed
interval tests. -/
namespace LinearMatroid.GapLocalization

/-- A slot counts cheaper chain members. A source knows an upper
bound u and tests whether its slot is strictly below u. A target
makes the dual test at l. Reversal pins both slots. -/
theorem pin (a b u l x y : Nat)
    (prices : a ≤ u ∧ u ≤ l ∧ l ≤ b)
    (other : x ≤ u ∧ l ≤ y)
    (probeA : a < u ↔ x < u) (probeB : l < b ↔ l < y)
    (reversed : y ≤ x) : a = u ∧ b = u ∧ l = u ∧ x = u ∧ y = u := by
  omega

/-- Even if different completions reverse different edges, each
endpoint of such an edge has a publicly determined slot. -/
theorem fixed (a b u l x y i j : Nat)
    (prices : a ≤ u ∧ u ≤ l ∧ l ≤ b)
    (other : x ≤ u ∧ l ≤ y)
    (probeA : a < u ↔ x < u) (probeB : l < b ↔ l < y)
    (reversed : y ≤ x)
    (bounds : i ≤ u ∧ l ≤ j)
    (againA : a < u ↔ i < u) (againB : l < b ↔ l < j) :
    i = u ∧ j = u := by
  have := pin a b u l x y prices other probeA probeB reversed
  omega

structure Gap where
  size : Nat
  matching : Nat
  sampled : Nat
  exceptions : Nat
  failure : Nat

/-- The shortest witness ends in this gap. All its sampled edges
therefore lack chain witnesses. A failed test pays the full matching. -/
def Valid (q k : Nat) (g : Gap) :=
  g.sampled ≤ g.exceptions ∧
  (k ≤ g.matching → g.matching ≤ q*g.sampled ∨ g.matching ≤ g.failure)

def excess (d k : Nat) (g : Gap) :=
  if d*k < g.size then g.matching else 0

def sum (gs : List Gap) (f : Gap → Nat) := (gs.map f).sum

theorem single (d q k : Nat) (g : Gap) (v : Valid q k g) :
    d*excess d k g ≤ g.size + d*(q*g.exceptions + g.failure) := by
  unfold excess
  split
  · by_cases a : k ≤ g.matching
    · have b := Nat.mul_le_mul_left q v.1
      have c : g.matching ≤ q*g.exceptions+g.failure := by
        have := v.2 a
        omega
      have := Nat.mul_le_mul_left d c
      omega
    · have := Nat.mul_le_mul_left d (Nat.le_of_not_ge a)
      omega
  · simp

theorem budget (d q k : Nat) (gs : List Gap) (v : ∀ g ∈ gs, Valid q k g) :
    d * sum gs (excess d k) ≤ sum gs Gap.size +
      d*(q * sum gs Gap.exceptions + sum gs Gap.failure) := by
  induction gs with
  | nil => simp [sum]
  | cons g gs ih =>
    have h := single d q k g (v _ (by simp))
    have t := ih (fun x hx => v x (by simp [hx]))
    unfold sum at *
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

/-- The shortest interval with a matching of size h lies inside
the actual gap, even if it uses different edges. -/
theorem shortest (ν : Nat → Nat) (endPos h cut : Nat)
    (actual : ν endPos = h) (first : ∀ j, h ≤ ν j → cut ≤ j) :
    cut ≤ endPos := first _ (by omega)

end LinearMatroid.GapLocalization
