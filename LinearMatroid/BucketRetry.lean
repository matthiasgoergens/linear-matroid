import LinearMatroid.OnlineMerge
import LinearMatroid.PrefixOracle

namespace LinearMatroid.BucketRetry

/-- A bucket cannot contain two consecutive pivot ranks. -/
theorem separated (b i j q : Nat) (space : i+b ≤ j)
    (lo : q*b ≤ i) (hi : j < (q+1)*b) : False := by
  rw [Nat.add_mul, Nat.one_mul] at hi
  omega

/-- The loss of two successive weighted median tests pays for
doubling every compatible nonblank record after a miss. -/
theorem boost (blank active first second kept : Nat)
    (votes : first ≤ 2*active)
    (one two : Nat) (h₁ : 2*one ≤ first) (h₂ : 2*two ≤ one)
    (left : kept ≤ two) (same : second = blank + 2*kept) :
    second ≤ blank + active := by omega

/-- A witness pays a bit for each clean miss, including repeated
misses of the same label. The other direction charges code bits. -/
inductive History : Nat → Nat → Nat → Prop
  | nil (credit : Nat) : History credit 0 0
  | miss {credit failures cost : Nat}
      (rest : History credit failures cost) :
      History (credit+1) (failures+1) cost
  | split {credit failures cost bits : Nat}
      (rest : History (credit+bits) failures cost) :
      History credit failures (cost+bits)

theorem bill {c f b : Nat} (h : History c f b) : f ≤ c+b := by
  induction h <;> omega

/-- Each completed pass over the pending set charges all eventual
clean omissions, and can attempt at most h dirty labels. -/
theorem rounds (n h finalClean passes attempts good budget k : Nat)
    (nonempty : 0 < passes)
    (fair : passes * finalClean ≤ good)
    (small : good ≤ budget)
    (dirty : attempts ≤ good + passes*h)
    (volume : attempts ≤ passes*n)
    (enough : (k+1)*budget ≤ attempts) :
    k*finalClean ≤ h ∧ (k+1)*finalClean ≤ n := by
  have a := Nat.mul_le_mul_left (k+1) (Nat.le_trans fair small)
  rw [Nat.mul_left_comm (k+1) passes finalClean] at a
  have b := Nat.mul_le_mul_left k (Nat.le_trans fair small)
  rw [Nat.mul_left_comm k passes finalClean] at b
  rw [Nat.add_mul, Nat.one_mul] at enough
  have cap : (k+1)*budget ≤ attempts := by rw [Nat.add_mul, Nat.one_mul]; exact enough
  constructor
  · exact Nat.le_of_mul_le_mul_left (by omega : passes*(k*finalClean) ≤ passes*h) nonempty
  · exact Nat.le_of_mul_le_mul_left (Nat.le_trans a (Nat.le_trans cap volume)) nonempty

end LinearMatroid.BucketRetry
