import Std

/-! Error of a scaled pilot on a possibly nondistributive lattice. -/
namespace LinearMatroid.LatticePilot

structure Cuts (α : Type) where
  le : α → α → Prop
  m : α → α → α
  j : α → α → α
  left : ∀ x y, le (m x y) x
  inside : ∀ u w z, le u w → le u (j u (m z w)) ∧ le (j u (m z w)) w
  slide : ∀ u w z, le u w → m u (m z w) = m z u
  nest : ∀ v y z, le v y → m v (m y z) = m v z

variable {α : Type} (l : Cuts α)
def Super (F : α → Int) := ∀ x y, F x + F y ≤ F (l.m x y) + F (l.j x y)
def Best (F : α → Int) (v : α) := ∀ x, F x ≤ F v
def credit (F : α → Int) (v u : α) := F v - F (l.m v u)

theorem step {F G H : α → Int} {v y u w : α} {b : Int}
    (sf : Super l F) (sg : Super l G) (fv : Best F v) (gy : Best G y)
    (vy : l.le v y) (uw : l.le u w)
    (bound : ∀ x, F x ≤ -H x ∧ G x ≤ -H x)
    (tight : F u = -H u)
    (bill : ∀ x, l.le u x → l.le x w → H u - H x ≤ b)
    (inc : ∀ x z, l.le x z → G x - F x ≤ G z - F z)
    (kind : (F u = G u ∧ (∀ x, F x ≤ G x)) ∨ (∀ x, G x ≤ F x)) :
    max 0 (G y - F v) + credit l F v u ≤ b + credit l G y w := by
  have move (Q : α → Int) (sq : Super l Q) (eq : Q u = -H u)
      (bd : ∀ x, Q x ≤ -H x) (z : α) :
      Q (l.m z w) ≤ Q (l.m z u) + b := by
    obtain ⟨a,c⟩ := l.inside u w z uw
    have t := bill _ a c
    have p := sq u (l.m z w)
    rw [l.slide u w z uw] at p
    have := bd (l.j u (l.m z w))
    omega
  unfold credit
  rcases kind with ⟨eq,up⟩ | down
  · have h := move G sg (eq.symm.trans tight) (fun x => (bound x).2) y
    have a := sf v (l.m y u)
    rw [l.nest v y u vy] at a
    have c := fv (l.j v (l.m y u))
    have e := inc (l.m y u) u (by
      rw [← l.slide u w y uw]
      exact l.left _ _)
    have := gy v
    have := up v
    omega
  · have h := move F sf tight (fun x => (bound x).1) v
    have a := sg v (l.m y w)
    rw [l.nest v y w vy] at a
    have c := gy (l.j v (l.m y w))
    have e := inc (l.m v w) v (l.left _ _)
    have := fv y
    have := down y
    omega

def total (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total a n + a n

theorem error (f c b : Nat → Int) (n : Nat) (bottom top : Int)
    (steps : ∀ i, i < n → max 0 (f (i+1) - f i) + c i ≤ b i + c (i+1))
    (start : c 0 = f 0 + bottom) (pos : 0 ≤ c 0)
    (finish : c n = 0) (last : -top ≤ f n) :
    total (fun i => max (f (i+1) - f i) (f i - f (i+1))) n ≤
      2 * total b n + top - bottom := by
  have aux (k : Nat) (hk : k ≤ n) :
      total (fun i => max (f (i+1) - f i) (f i - f (i+1))) k +
        f k - f 0 + 2 * c 0 ≤ 2 * total b k + 2 * c k := by
    induction k with
    | zero => simp [total]
    | succ i ih =>
      have := steps i hk
      have := ih (by omega)
      rw [total, total]
      omega
  have := aux n (by omega)
  omega

/-- Aggregate rank defect after summing the lost and gained coefficients. -/
theorem defect (r m j s loss gain extra : Int)
    (gap : r - m - j = s + loss)
    (pay : extra ≤ s) (coeff : -loss - extra ≤ gain) :
    m + j ≤ r + gain := by omega

end LinearMatroid.LatticePilot
