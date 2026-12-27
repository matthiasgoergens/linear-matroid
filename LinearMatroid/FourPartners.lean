import Std

/-! Counting inversion witnesses across a cut. A row pairs a greedy
winner in one order with a greedy winner in the other order. -/
namespace LinearMatroid.FourPartners

structure Row where
  left : Bool  -- in A
  right : Bool -- in B
  common : Bool -- first winner in W
  fixed : Bool -- identity pair on a common winner
  disjoint : (left && common) = false
  identity : (common && fixed && right) = false

def hit (r : Row) := (r.left && r.right).toNat

/-- A common prediction won in both scans is fixed. A common label
won only in the first scan is charged to a miss of the second. -/
theorem rows (rs : List Row) :
    (rs.map (fun r => r.left.toNat + r.right.toNat +
      (r.common && r.fixed).toNat)).sum ≤
      rs.length + (rs.map hit).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h : r.left.toNat + r.right.toNat + (r.common && r.fixed).toNat ≤
        1 + hit r := by
      obtain ⟨l,b,c,f,d,i⟩ := r
      cases l <;> cases b <;> cases c <;> cases f <;> simp [hit] at d i ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- An owner has a matched neighbour with the opposite coin and s
other neighbours. Of 2^(s+1) bit patterns, exactly 2^s - 1 hit it. -/
theorem star (s : Nat) : 8 * (2^s - 1) ≤ (s+1) * (2 * 2^s) := by
  match s with
  | 0 | 1 | 2 => decide
  | k+3 =>
    have := Nat.mul_le_mul_right (2 * 2^(k+3)) (show 4 ≤ k+3+1 by omega)
    omega

/-- Each entry records the number of unpaired neighbours and
the number of draws hitting the owner, over a common sample space. -/
structure Owner (draws : Nat) where
  others : Nat
  hits : Nat
  uniform : ∃ reps, draws = 2 * 2^others * reps ∧ hits = (2^others-1) * reps

theorem owners {draws : Nat} (os : List (Owner draws)) :
    8 * (os.map Owner.hits).sum ≤ (os.map (fun o => o.others+1)).sum * draws := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have h : 8 * o.hits ≤ (o.others+1) * draws := by
      obtain ⟨r,e,f⟩ := o.uniform
      rw [f,congrArg (fun z => (o.others+1)*z) e,← Nat.mul_assoc,← Nat.mul_assoc (o.others+1)]
      exact Nat.mul_le_mul_right r (star o.others)
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_mul]
    omega

/-- The cut capacity includes four units for each outside endpoint.
The error variables bound twice the expected number of missed marks. -/
theorem cut (a b w x y rank ep eq hits edges : Rat)
    (lower : a+b+w ≤ 2*rank+ep+eq+2*hits)
    (upper : 8*hits ≤ edges) :
    4*(x+y+w-2*rank-ep-eq) ≤ 4*(x-a)+4*(y-b)+edges := by
  grind

end LinearMatroid.FourPartners
