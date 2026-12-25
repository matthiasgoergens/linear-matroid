import LinearMatroid.TwoScale
import LinearMatroid.BatchBases

namespace LinearMatroid.SharedQuota

/-- A rejection sample in each direction on the same compressed tree.
The input bounds allow one full stride of slack per batch. -/
theorem residual {a L n h d e p q z w t s : Nat}
    (pos : 0 < a) (density : L ≤ a*n) (packing : a*a*h ≤ 18*L)
    (sample : a*s ≤ L+a*h)
    (closed : d+e = L) (rest : t+z+w = L)
    (forward : d ≤ a*p+a*h) (backward : e ≤ a*q+a*h)
    (left : a*p ≤ z+a*h) (right : a*q ≤ w+a*h) :
    s ≤ 19*n ∧ t ≤ 72*n := by
  have ah : a*h ≤ 18*n := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc, Nat.mul_left_comm a 18]
    exact Nat.le_trans packing (Nat.mul_le_mul_left 18 density)
  have hh : h ≤ a*h := Nat.le_mul_of_pos_left _ pos
  have ss : s ≤ n+h := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    omega
  omega

theorem truncated (b x y : Nat) :
    min b x < min b y ↔ x < b ∧ x < y := by omega

open BatchBases
/-- Spare budget can absorb a jump larger than one. -/
theorem pad {d r x y : Nat} (s : Scan d r x y) (k : Nat) :
    Scan d (r+k) x y := by
  induction s with
  | done => exact .done _
  | skip _ _ l h => exact .skip l h
  | light _ _ l h =>
    rw [Nat.add_right_comm _ 1 k] at h ⊢
    exact .light l h

open Classical
noncomputable section
variable {α : Type}

/-- Totals of the light count and its square over fair sample strings.
Here the value function may have arbitrary integral increments. -/
def totals (f : Mask α → Nat) : List α → Mask α → Nat × Nat
  | [], _ => (0,0)
  | x::xs, S =>
    let (a,b) := totals f xs (add x S)
    let (u,v) := totals f xs S
    if f S < f (add x S) then
      (2^(xs.length+1)+a+u, 2^(xs.length+1)+2*(a+u)+b+v)
    else (a+u,b+v)

theorem valid (f : Mask α → Nat) (R : Nat) (cap : ∀ S, f S ≤ R)
    (mono : ∀ x S, f S ≤ f (add x S)) (xs : List α) (S : Mask α) :
    Scan xs.length (R-f S) (totals f xs S).1 (totals f xs S).2 := by
  induction xs generalizing S with
  | nil => exact .done _
  | cons x xs ih =>
    have l := ih (add x S)
    have r := ih S
    have := mono x S
    have := cap (add x S)
    simp only [totals, List.length_cons]
    by_cases h : f S < f (add x S)
    · simp only [h]
      have p := pad l (f (add x S) - f S - 1)
      rw [show R-f (add x S)+(f (add x S)-f S-1) = R-f S-1 by omega] at p
      rw [show R-f S = R-f S-1+1 by omega] at r ⊢
      exact .light p r
    · simp only [h]
      rw [show f (add x S) = f S by omega] at l
      exact .skip l r

theorem momentsBound (f : Mask α → Nat) (R : Nat) (cap : ∀ S, f S ≤ R)
    (mono : ∀ x S, f S ≤ f (add x S)) (zero : f (fun _ => False) = 0)
    (xs : List α) :
    let v := totals f xs (fun _ => False)
    v.1 ≤ 2^xs.length*(2*R) ∧ v.2 ≤ 2^xs.length*(4*R*R+2*R) := by
  simpa [zero] using moments (valid f R cap mono xs (fun _ => False))

end
end LinearMatroid.SharedQuota
