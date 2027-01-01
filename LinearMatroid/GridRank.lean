import Std

/-! Discrete integration of rounded marginal costs. -/
namespace LinearMatroid.GridRank

theorem separate (q a b : Int) (pos : 0 < q) (bound : q*a < q*b+q) :
    a ≤ b := by
  apply Classical.byContradiction
  intro h
  have e := Int.mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) (show 0 ≤ q by omega)
  rw [Int.mul_add, Int.mul_one] at e
  omega

/-- Integer candidates on a square. The common scale may include a
multiplier and a modular offset in the target values a,b,c,d. -/
theorem diamond (q a b c d i j k l : Int) (pos : 0 < q)
    (sq : a+b = c+d)
    (ha : -q < 4*(a-q*i) ∧ 4*(a-q*i) < q)
    (hb : -q < 4*(b-q*j) ∧ 4*(b-q*j) < q)
    (hc : -q < 4*(c-q*k) ∧ 4*(c-q*k) < q)
    (hd : -q < 4*(d-q*l) ∧ 4*(d-q*l) < q) :
    i+j = k+l := by
  apply Int.le_antisymm
  · apply separate q _ _ pos
    rw [Int.mul_add, Int.mul_add]
    omega
  · apply separate q _ _ pos
    rw [Int.mul_add, Int.mul_add]
    omega

theorem diminishing (q a b i j : Int) (pos : 0 < q) (ord : b ≤ a)
    (ha : 4*(a-q*i) < q) (hb : -q < 4*(b-q*j)) : j ≤ i :=
  separate q j i pos (by omega)

variable {α σ : Type} (add : σ → α → σ) (g : σ → α → Int)

def path (s : σ) : List α → Int
  | [] => 0
  | x::xs => g s x + path (add s x) xs

/-- Any local rule satisfying the square identities integrates to
a well-defined total on permutations. Use set insertion for add,
giving already present elements marginal zero. -/
theorem integrate
    (comm : ∀ s x y, add (add s x) y = add (add s y) x)
    (sq : ∀ s x y, g s x + g (add s x) y = g s y + g (add s y) x)
    {xs ys : List α} (p : xs.Perm ys) (s : σ) :
    path add g s xs = path add g s ys := by
  induction p generalizing s with
  | nil => rfl
  | cons x _ ih => simp only [path, ih]
  | swap x y xs =>
    simp only [path, ← Int.add_assoc]
    rw [sq s y x, comm s y x]
  | trans _ _ h k => exact (h s).trans (k s)

end LinearMatroid.GridRank
