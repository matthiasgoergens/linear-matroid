import LinearMatroid.SiblingOrder

/-! The alternating end-peel obstruction to omitting depth information. -/
namespace LinearMatroid.AlternatingPeel

/-- Rank r+t after imposing a department quota t.
u counts markers up to the quota and p counts payload elements. -/
def rk (r t p u : Nat) := min (r+t) (p+u)

theorem gain (r t p u : Nat) (hp : p < r) (hu : u ≤ t) :
    rk r t (p+1) u = rk r t p u + 1 ∧
    (u < t → rk r t p (u+1) = rk r t p u + 1) := by
  unfold rk
  omega

/-- The earlier prefix has p payloads and u markers (u ≤ t).
The sample contains s payloads and z markers raising the capped count by w.
The full interval saturates rank when combined with the prefix. -/
theorem discrepancy (r k t p u n s z w : Nat)
    (small : p ≤ r) (quota : u ≤ t) (markers : z ≤ 2*t)
    (shape : n+2*p = 2*r ∨ n+2*p = 2*r+k)
    (walk : Int) (hw : walk = 2*(s:Int)-n) :
    2*((s:Int)+z+(r+t-rk r t p u : Nat) -
        2*((rk r t (p+s) (u+w) - rk r t p u : Nat) : Int))
      ≤ (walk.natAbs : Int) + k + 6*t := by
  unfold rk
  omega

/-- Sum over the two equally likely increments at each step. -/
def cube (f : Int → Int) : Nat → Int → Int
  | 0, z => f z
  | m+1, z => cube f m (z-1) + cube f m (z+1)

theorem variance (m : Nat) (z : Int) :
    cube (fun w => w*w) m z = 2^m*(z*z+m) := by
  induction m generalizing z with
  | zero => simp [cube]
  | succ m ih =>
    rw [cube,ih,ih,Int.pow_succ,Int.natCast_succ]
    grind

private theorem sqnn (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · simpa only [Int.neg_mul_neg] using Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)

theorem absolute (m : Nat) (z k : Int) :
    2*k*cube (fun w => w.natAbs) m z ≤
      cube (fun w => w*w) m z + 2^m*k*k := by
  induction m generalizing z with
  | zero =>
    simp only [cube,Int.pow_zero]
    have e : (z.natAbs : Int) = z ∨ (z.natAbs : Int) = -z := by omega
    have h := sqnn (k-(z.natAbs:Int))
    rcases e with e|e <;> rw [e] at h ⊢ <;> grind
  | succ m ih =>
    have := ih (z-1)
    have := ih (z+1)
    rw [cube,cube,Int.pow_succ]
    grind

theorem walkBound (m : Nat) (k : Int) (pos : 0 < k) (len : (m:Int) ≤ 2*k*k) :
    cube (fun w => w.natAbs) m 0 ≤ 2^m*(2*k) := by
  have h := absolute m 0 k
  rw [variance] at h
  have a := Int.mul_le_mul_of_nonneg_left len (show (0:Int) ≤ 2^m from
    Int.pow_nonneg (by decide))
  apply Int.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
  have b := Int.mul_nonneg (show (0:Int) ≤ 2^m from Int.pow_nonneg (by decide))
    (sqnn k)
  grind

/-- A label in payload block i precedes the marker of block i,
whereas a label in a later payload block does not. -/
theorem recover (i j : Nat) (report : ∀ b, i ≤ b ↔ j ≤ b) : i = j :=
  Nat.le_antisymm ((report j).mpr (Nat.le_refl _)) ((report i).mp (Nat.le_refl _))

/-- Even permuting only payload winners, with k lanes of 2a blocks each. -/
theorem messages (a k : Nat) :
    a^(a*k) ≤ (SiblingOrder.fact (a+a))^k := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (SiblingOrder.tail a a) k

end LinearMatroid.AlternatingPeel
