import Std

/-! Sequential forecasts from integer code masses. -/
namespace LinearMatroid.EdgeScreen

/-- Count missed ones and included zeroes. Correct predictions cost nothing. -/
inductive Path (D : Nat) : Nat → Nat → Nat → Nat → Prop
  | done (a) : Path D a a 0 0
  | right {a b c m f} (h : b ≤ a) (tail : Path D b c m f) : Path D a c m f
  | miss {a b c m f} (h : D*b ≤ a) (tail : Path D b c m f) : Path D a c (m+1) f
  | extra {a b c m f}
      (drop : b + (D-1)*b ≤ (D-1)*a)
      (tail : Path D b c m f) : Path D a c m (f+1)

/-- A factor D per miss and at least a factor two per D extras. -/
theorem bound {D a c m f : Nat} (d : 1 < D) (p : Path D a c m f) :
    D^m * c ≤ a ∧ D^f*c ≤ (D-1)^f*a := by
  induction p with
  | done => simp
  | right h _ ih =>
    exact ⟨Nat.le_trans ih.1 h, Nat.le_trans ih.2 (Nat.mul_le_mul_left _ h)⟩
  | @miss a b c m f h _ ih =>
    have inc : b ≤ a := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) h
    constructor
    · rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ D]
      exact Nat.le_trans (Nat.mul_le_mul_left D ih.1) h
    · exact Nat.le_trans ih.2 (Nat.mul_le_mul_left _ inc)
  | @extra a b c m f drop _ ih =>
    have eq : D*b = b + (D-1)*b := by
      conv => lhs; lhs; rw [show D = 1+(D-1) by omega]
      rw [Nat.add_mul,Nat.one_mul]
    rw [← eq] at drop
    have inc : b ≤ a := by
      have h := Nat.mul_le_mul_right a (show D-1 ≤ D by omega)
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans drop h) (by omega)
    refine ⟨Nat.le_trans ih.1 inc, ?_⟩
    rw [Nat.pow_succ,Nat.pow_succ]
    have h := Nat.mul_le_mul_left D ih.2
    have g := Nat.mul_le_mul_left ((D-1)^f) drop
    grind

/-- Construct the path directly from the two child masses on each
visited branch. The false child is listed first. -/
inductive Tape : Nat → Nat → Type where
  | leaf (c : Nat) : Tape c c
  | zero {u c : Nat} (v : Nat) (tail : Tape u c) : Tape (u+v) c
  | one {v c : Nat} (u : Nat) (tail : Tape v c) : Tape (u+v) c

def errors (D : Nat) {a c : Nat} : Tape a c → Nat × Nat
  | .leaf _ => (0,0)
  | @Tape.zero u _ v tail =>
      let (m,f) := errors D tail
      (m, if u+v ≤ D*v then f+1 else f)
  | @Tape.one v _ u tail =>
      let (m,f) := errors D tail
      (if u+v ≤ D*v then m else m+1, f)

theorem forecast {D a c : Nat} (d : 1 < D) (t : Tape a c) :
    D^(errors D t).1 * c ≤ a ∧
    D^(errors D t).2 * c ≤ (D-1)^(errors D t).2 * a := by
  apply bound d
  induction t with
  | leaf c => exact .done c
  | @zero u c v tail ih =>
    by_cases h : u+v ≤ D*v
    · simp only [errors,h,ite_true]
      apply Path.extra _ ih
      have eq : D*v = v + (D-1)*v := by
        conv => lhs; lhs; rw [show D = 1+(D-1) by omega]
        rw [Nat.add_mul,Nat.one_mul]
      rw [Nat.mul_add (D-1) u v]
      omega
    · simp only [errors,h,ite_false]
      exact Path.right (by omega) ih
  | @one v c u tail ih =>
    by_cases h : u+v ≤ D*v
    · simp only [errors,h,ite_true]
      exact Path.right (by omega) ih
    · simp only [errors,h,ite_false]
      exact Path.miss (by omega) ih

end LinearMatroid.EdgeScreen
