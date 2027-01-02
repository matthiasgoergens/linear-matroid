import LinearMatroid.PivotClaws

/-! Density amplification and charging disjoint screens. -/
namespace LinearMatroid.PivotBlocks

/-- An 8d-core loses fewer than v edges on contracting its trees.
Disjoint closed neighbourhoods have at least 3d vertices apiece. -/
theorem amplify (d v c e next : Nat) (pos : 1 ≤ d)
    (pack : 3*d*c ≤ v) (dense : 8*d*v ≤ e) (loss : e ≤ next + v) :
    16*(d*d)*c ≤ next := by
  have h := Nat.mul_le_mul_left (7*d) pack
  have dv := Nat.mul_le_mul_right v pos
  simp only [Nat.mul_assoc,Nat.one_mul,Nat.mul_left_comm d 3] at *
  omega

/-- Lift by joining endpoints to their cluster centres. Every tree
edge added pays for at most one additional vertex. -/
theorem lift (b e v t : Nat) (extra : e ≤ b*(e-v))
    (paths : t ≤ 4*e) : e+t ≤ 5*b*((e+t)-(v+t)) := by
  rw [Nat.add_sub_add_right,Nat.mul_assoc]
  omega

/-- Squaring d in the next graph turns exponent s-1 into 2s-1. -/
theorem scale (d c v a b e t : Nat) (pack : c*d ≤ v)
    (small : e*a ≤ b*(a+c)) (paths : t ≤ 4*e) :
    (e+t)*(a*d) ≤ 5*b*(a*d+v) := by
  calc
    _ ≤ 5*e*(a*d) := Nat.mul_le_mul_right _ (by omega)
    _ = 5*(e*a)*d := by simp only [Nat.mul_assoc]
    _ ≤ 5*(b*(a+c))*d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
    _ = 5*b*(a*d+c*d) := by rw [← Nat.add_mul]; simp only [Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem exponent (d r : Nat) :
    (d*d)^(2^r-1)*d = d^(2^(r+1)-1) := by
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ]
  have := Nat.two_pow_pos r
  congr 1
  rw [Nat.pow_succ]
  omega

/-- Pre-tail failed blocks, with one distinct centre each. -/
theorem failures (sizes : List Nat) (a b k : Nat)
    (small : ∀ e ∈ sizes, e*a ≤ b*(a+k)) :
    sizes.sum*a ≤ sizes.length * (b*(a+k)) := by
  induction sizes with
  | nil => simp
  | cons e sizes ih =>
    have := ih (fun x h => small x (by simp [h]))
    have := small e (by simp)
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.add_mul sizes.length,Nat.one_mul]
    omega

theorem absorb (a b d k f volume : Nat) (pos : 0 < a)
    (cap : f ≤ a*d) (cost : volume*a ≤ f*(b*(a+k))) :
    volume ≤ b*(f+d*k) := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ _ := cost
    _ = b*(f*a + f*k) := by rw [← Nat.mul_add, Nat.mul_left_comm]
    _ ≤ b*(f*a + a*d*k) := Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right k cap) _)
    _ = _ := by rw [Nat.mul_assoc b,Nat.add_mul f, Nat.mul_assoc a, Nat.mul_comm a]

/-- Successful blocks pay a fraction 1/b of their witnesses.
The remaining witnesses are charged by failed volume or the sparse tail. -/
theorem roundBill (a k next p s missed retired b : Nat)
    (pos : 1 ≤ b) (size : 2*p+s ≤ a+k) (few : s ≤ k)
    (paid : p ≤ b*retired + missed) (drop : next+retired ≤ 2*p+s) (mono : next+retired ≤ a+k) :
    a + 2*b*next ≤ 2*b*(a+k) + k + 2*missed := by
  have h := Nat.mul_le_mul_left b mono
  have h2 := Nat.mul_le_mul_right (a+k-(next+retired)) pos
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [Nat.one_mul,Nat.mul_sub b,Nat.mul_add b,Nat.mul_add b] at h2
  rw [Nat.mul_assoc,Nat.mul_assoc 2 b (a+k),Nat.mul_add b]
  omega

end LinearMatroid.PivotBlocks
