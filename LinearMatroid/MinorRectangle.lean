import Std

/-! Uniqueness of a rectangular completion by two-sided tests.
The left tests come from the first candidate and the right probes
from the second. They need not agree away from the rectangle. -/
namespace LinearMatroid.MinorRectangle

abbrev Vec (α : Type) := α → Bool
def plus (x y : Vec α) : Vec α := fun i => x i ^^ y i
def zero : Vec α := fun _ => false

theorem complete {R C I J X Y : Type}
    (A B : Vec C → Vec R) (project : Vec C → Vec J)
    (inject : Vec I → Vec R) (delta : Vec J → Vec I)
    (left : Vec R → Vec X) (right : Vec Y → Vec C)
    (rect : ∀ v, plus (A v) (B v) = inject (delta (project v)))
    (zin : inject zero = zero)
    (detect : ∀ w, left (inject w) = zero → w = zero)
    (cover : ∀ u, ∃ v, project (right v) = u)
    (cross : ∀ v, left (plus (A (right v)) (B (right v))) = zero) :
    A = B := by
  funext z
  obtain ⟨v,hv⟩ := cover (project z)
  have h := cross v
  rw [rect, hv] at h
  have eq := rect z
  rw [detect _ h, zin] at eq
  funext i
  have e := congrFun eq i
  simp only [plus, zero] at e
  cases a : A z i <;> cases b : B z i <;> simp_all

/-- Evaluating a dependency from B with the tests from A.
The visible basis terms agree and the other basis terms vanish. -/
theorem cross {R C X Y : Type}
    (A B : Vec C → Vec R) (left : Vec R → Vec X)
    (right : Vec Y → Vec C) (units : Vec Y → Vec R)
    (linear : ∀ x y, left (plus x y) = plus (left x) (left y))
    (witness : ∀ v, left (plus (A (right v)) (units v)) = zero)
    (dependency : ∀ v, plus (B (right v)) (units v) = zero) :
    ∀ v, left (plus (A (right v)) (B (right v))) = zero := by
  intro v
  have he : B (right v) = units v := by
    funext i
    have e := congrFun (dependency v) i
    simp only [plus, zero] at e
    cases a : B (right v) i <;> cases b : units v i <;> simp_all
  rw [he, linear]
  simpa only [linear] using witness v

/-- An independent contraction of size c followed by a set of size
r' (the residual rank) fits in a full rank-sized set. -/
theorem minorLoss (n c r' k full : Nat)
    (fits : c+r' ≤ n) (near : min n (c+r') ≤ full+k) :
    r' - (full-c) ≤ k := by omega

/-- The normalised error k/n is at most order 1/sqrt(d), so the
repair surcharge fits the wire budget when P^2 ≤ d^3. -/
theorem pay (n k d p : Nat)
    (loss : d * k^2 ≤ n^2) (budget : p^2 ≤ d^3) (hd : 0 < d) :
    k*p ≤ n*d := by
  have h := Nat.mul_le_mul loss budget
  have h' : d * ((k*p)^2) ≤ d * ((n*d)^2) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    rw [← Nat.mul_assoc, Nat.mul_left_comm d (n^2), Nat.mul_comm d (d^2), ← Nat.pow_succ]
    exact h
  have hh := Nat.le_of_mul_le_mul_left h' hd
  apply Nat.le_of_not_gt
  intro bad
  exact (Nat.not_lt_of_ge hh) (Nat.pow_lt_pow_left bad (by decide))

end LinearMatroid.MinorRectangle
