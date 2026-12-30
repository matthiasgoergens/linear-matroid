import LinearMatroid.CountRepair

/-! Rank estimates for simultaneous prediction on a chain of quotients. -/
namespace LinearMatroid.FlagRadius
open CountRepair
variable {α : Type}

def Less (b a : Poly α) := ∀ U V, Sub U V → b.f V + a.f U ≤ a.f V + b.f U

def best (a : Poly α) (size : Mask α → Nat) (p : Mask α) :=
  ∀ t, 2 * a.f p + size t ≤ 2 * a.f t + size p

/-- Largest minimisers of twice rank minus size are nested. -/
theorem nested (a b : Poly α) (q : Less b a) (size : Mask α → Nat)
    (p r : Mask α) (x : best a size p) (y : best b size r)
    (modular : size (fun i => p i ∧ r i) + size (fun i => p i ∨ r i) =
      size p + size r)
    (largest : ∀ t, best b size t → Sub t r) : Sub p r := by
  let u := fun i => p i ∨ r i
  let d := fun i => p i ∧ r i
  have h : a.f d + a.f u ≤ a.f p + a.f r := a.sub p r
  have k := q r u (fun _ z => Or.inr z)
  have m := x d
  change size d + size u = _ at modular
  have opt : best b size u := by
    intro t
    have := y t
    omega
  exact fun i z => largest u opt i (.inl z)

/-- Half of every subset fits in the earlier contraction and
in the dual of the later contraction. -/
theorem halves (a b c d p r t : Nat)
    (first : 2*a + (p+t) ≤ 2*b + p)
    (last : 2*c + (r-t) ≤ 2*d + r)
    (bound : t ≤ r) :
    t ≤ 2*(b-a) ∧ 2*(c-d) ≤ t := by omega

/-- The chosen elements through the threshold span the whole prefix. -/
theorem spanStep (m b : Poly α) (q : Less m b)
    (p s t u : Mask α) (sub : Sub s p) (old : m.f s = m.f p)
    (part : Sub (fun i => p i ∨ t i) u) (surj : b.f (fun i => p i ∨ t i) = b.f u) :
    m.f (fun i => s i ∨ t i) = m.f u := by
  let v := fun i => p i ∨ t i
  let w := fun i => s i ∨ t i
  have h := q v u part
  have a := m.sub p w
  have c := m.mono s (fun i => p i ∧ w i) (fun i z => ⟨sub i z,.inl z⟩)
  have d := m.mono v (fun i => p i ∨ w i)
    (fun _ z => z.imp_right Or.inr)
  have e := m.mono w u (fun i z => part i (z.imp_left (sub i)))
  change b.f v = _ at surj
  change m.f w = _
  omega

/-- Above the threshold every selected element wins. -/
theorem gainStep (m a : Poly α) (q : Less a m)
    (s p : Mask α) (sub : Sub s p) (x : α)
    (gain : a.f p < a.f (add x p)) : m.f s < m.f (add x s) := by
  have h := q p (add x p) (fun _ z => Or.inr z)
  have u := m.sub p (add x s)
  have v := m.mono s (fun i => p i ∧ add x s i)
    (fun i z => ⟨sub i z,.inr z⟩)
  have w := m.mono (add x p) (fun i => p i ∨ add x s i)
    (fun _ z => by unfold add at *; grind)
  omega

end LinearMatroid.FlagRadius

namespace LinearMatroid.FlagRadius

/-- A common weight vector on the layer favours selecting positive
prefixes and omitting negative prefixes. -/
theorem support (terms : List (Nat × Nat × Nat))
    (h : ∀ p ∈ terms, p.2.1 ≤ 2*p.2.2) :
    (terms.map (fun p => p.1 * p.2.1)).sum ≤
    2 * (terms.map (fun p => p.1 * p.2.2)).sum := by
  induction terms with
  | nil => simp
  | cons p ps ih =>
    have a := Nat.mul_le_mul_left p.1 (h p (by simp))
    rw [← Nat.mul_assoc, Nat.mul_comm p.1 2, Nat.mul_assoc] at a
    specialize ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Each bit of the proposed forecast is a median in the hard law.
Counts use a common denominator N. -/
theorem median (N wins : Nat) (guess other : Bool)
    (inside : guess = false → 2*wins ≤ N)
    (outside : guess = true → N ≤ 2*wins) :
    (if guess then N-wins else wins) ≤ (if other then N-wins else wins) := by
  cases guess <;> cases other <;> simp_all <;> omega

end LinearMatroid.FlagRadius

namespace LinearMatroid.FlagRadius
open CountRepair
variable {α : Type}

/-- Place the weaker bucket minor at the smaller predicted set (larger
complement). The two size terms and the two total ranks cancel. -/
theorem uncross (a b : Poly α) (q : Less b a) (s t : Mask α) (h : Sub s t) :
    2*a.f s + 2*b.f t ≤ 2*a.f t + 2*b.f s := by
  have := q s t h
  omega

end LinearMatroid.FlagRadius
