import LinearMatroid.GapMerge

/-! Scores are scaled by a common positive denominator k. A uniform
slice has a units of rank, b units of nullity. -/
namespace LinearMatroid.UniformFlags

def score (u v a b : Nat) : Int := ↑(v*b) - ↑(u*a)

/-- z labels of this slice belong to X, w of them are actual winners.
At most b+e labels in the entire slice are losers. -/
theorem uniform (u v k a b z w e : Nat) (hu : k ≤ u) (hv : k ≤ v)
    (size : z ≤ a+b) (loss : z ≤ w+b+e) :
    score u v (min z a) (z - min z a) + ↑(k * min z a) ≤
      max 0 (score u v a b) + ↑(k*w) + ↑(k*e) := by
  unfold score
  by_cases h : z ≤ a
  · rw [Nat.min_eq_left h,Nat.sub_self,Nat.mul_zero]
    have := Nat.mul_le_mul_right z hu
    omega
  · rw [Nat.min_eq_right (by omega : a ≤ z)]
    have t := Nat.mul_le_mul_left k loss
    rw [Nat.mul_add,Nat.mul_add] at t
    have p := Nat.mul_le_mul_right (b-(z-a)) hv
    rw [Nat.mul_sub k b, Nat.mul_sub v b] at p
    have kv := Nat.mul_le_mul_left v (show z-a ≤ b by omega)
    have kk := Nat.mul_le_mul_left k (show z-a ≤ b by omega)
    have kz := Nat.mul_le_mul_left k (show a ≤ z by omega)
    have eq := Nat.mul_sub k z a
    omega

/-- In the whole matroid the rank r may exceed the sum t of the
slice ranks. This only improves the score inequality. -/
theorem aggregate (u v k t r n w e : Nat) (hu : k ≤ u) (le : t ≤ r)
    (s : Int)
    (localBound : score u v t (n-t) + ↑(k*t) ≤ s + ↑(k*w) + ↑(k*e)) :
    score u v r (n-r) + ↑(k*r) ≤ s + ↑(k*w) + ↑(k*e) := by
  have h := Nat.mul_le_mul_right (r-t) hu
  rw [Nat.mul_sub,Nat.mul_sub] at h
  have := Nat.mul_le_mul_left k le
  have := Nat.mul_le_mul_left u le
  have := Nat.mul_le_mul_left v (show n-r ≤ n-t by omega)
  unfold score at *
  omega

/-- At a fixed slope the penalty for including a block is its
negative part, for excluding it its positive part. -/
def neg (s : Int) := max 0 (-s)
def pos (s : Int) := max 0 s

/-- If the two adjacent cuts give a cheap left and right tail,
choose the side of their intervening block that costs zero. -/
theorem bridge (s left right h : Int) (l : left ≤ h) (r : right ≤ h) :
    left + pos s + right ≤ 2*h ∨ left + neg s + right ≤ 2*h := by
  unfold pos neg
  omega

/-- Every cut has one affordable side at the test slope. This follows
when the cut has small total penalty at some other slope, since the
two sums vary monotonically in opposite directions. -/
theorem sweep (xs : List Int) (left h : Int) (hh : 0 ≤ h) (hl : left ≤ h)
    (one : ∀ a b : List Int, xs = a ++ b →
      left + (a.map neg).sum ≤ h ∨ (b.map pos).sum ≤ h) :
    ∃ a b : List Int, xs = a ++ b ∧ left + (a.map neg).sum + (b.map pos).sum ≤ 2*h := by
  induction xs generalizing left with
  | nil => exact ⟨[],[],rfl,by simp; omega⟩
  | cons s xs ih =>
    by_cases ok : left + neg s ≤ h
    · obtain ⟨a,b,e,p⟩ := ih (left + neg s) ok (by
        intro a b he
        have := one (s::a) b (by simp [he])
        simpa [Int.add_assoc] using this)
      exact ⟨s::a,b,by simp [e],by simpa [Int.add_assoc] using p⟩
    · have right := (one [s] xs rfl).resolve_left (by simpa using ok)
      rcases bridge s left _ h hl right with p|p
      · exact ⟨[],s::xs,rfl,by simpa [Int.add_assoc] using p⟩
      · exact ⟨[s],xs,rfl,by simpa using p⟩

theorem transfer (k d e c h : Nat) (kp : 0 < k) (q s best : Int)
    (hidden : q + ↑(k*d) ≤ s + ↑(k*e))
    (bridgeCost : s ≤ best + ↑(k*h)) (chosen : best ≤ q + ↑(k*c)) :
    d ≤ e + h + c := by
  apply Nat.le_of_mul_le_mul_left _ kp
  rw [Nat.mul_add,Nat.mul_add]
  omega

end LinearMatroid.UniformFlags
