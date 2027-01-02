import Std

/-! Switching pairings by restriction in a binary matroid. Vectors on
a cube are represented recursively by their two halves. -/
namespace LinearMatroid.RateCube

abbrev V : Nat → Type
  | 0 => Bool
  | n+1 => V n × V n

def add : (n : Nat) → V n → V n → V n
  | 0, x, y => Bool.xor x y
  | n+1, x, y => (add n x.1 y.1, add n x.2 y.2)

def zero : (n : Nat) → V n
  | 0 => false
  | n+1 => (zero n, zero n)

/-- Coefficients on upper-set indicators to values, and conversely. -/
def zeta : (n : Nat) → V n → V n
  | 0, x => x
  | n+1, x => (zeta n x.1, add n (zeta n x.1) (zeta n x.2))

theorem cancel (n : Nat) (x y : V n) : add n x (add n x y) = y := by
  induction n with
  | zero => change Bool at x y; cases x <;> cases y <;> rfl
  | succ n ih => simp [add, ih] <;> rfl

private theorem pairEq {A : Type} {a b c d : A} (x : a = b) (y : c = d) : (a,c) = (b,d) := by grind

theorem linear (n : Nat) (x y : V n) :
    zeta n (add n x y) = add n (zeta n x) (zeta n y) := by
  have mix (m : Nat) (a b c d : V m) :
      add m (add m a b) (add m c d) = add m (add m a c) (add m b d) := by
    induction m with
    | zero =>
      change Bool at a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    | succ m ih => simp only [add]; exact pairEq (ih ..) (ih ..)
  induction n with
  | zero => rfl
  | succ n ih => simp only [add, zeta, ih]; exact pairEq rfl (mix ..)

theorem inverse (n : Nat) (x : V n) : zeta n (zeta n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeta, linear, ih, cancel] <;> rfl

theorem vanishes (n : Nat) (x y : V n) : add n x y = zero n ↔ x = y := by
  induction n with
  | zero => change Bool at x y; cases x <;> cases y <;> simp [add, zero] <;> grind
  | succ n ih =>
    change V n × V n at x y
    cases x; cases y
    simp only [add, zero]
    rw [Prod.mk.injEq, Prod.mk.injEq, ih, ih]

/-- No support on indices containing coordinate j. -/
def absent : (n j : Nat) → V n → Prop
  | 0, _, _ => True
  | n+1, 0, x => x.2 = zero n
  | n+1, j+1, x => absent n j x.1 ∧ absent n j x.2

/-- Equal entries on the two ends of every j-edge. -/
def paired : (n j : Nat) → V n → Prop
  | 0, _, _ => True
  | _+1, 0, x => x.1 = x.2
  | n+1, j+1, x => paired n j x.1 ∧ paired n j x.2

theorem kernel (n j : Nat) (x : V n) : absent n j (zeta n x) ↔ paired n j x := by
  have shift (m i : Nat) (a b : V m) (ha : absent m i a) :
      absent m i (add m a b) ↔ absent m i b := by
    induction m generalizing i with
    | zero => simp [absent]
    | succ m ih =>
      cases i with
      | zero => simp only [absent, add, vanishes] at *; grind
      | succ i =>
        simp only [absent, add] at *
        rw [ih i _ _ ha.1, ih i _ _ ha.2]
  induction n generalizing j with
  | zero => simp [absent, paired]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [absent, zeta, paired, vanishes]
      exact ⟨fun h => by simpa only [inverse] using congrArg (zeta n) h, congrArg _⟩
    | succ j =>
      simp only [absent, zeta, paired]
      constructor
      · intro h
        exact ⟨(ih j x.1).mp h.1, (ih j x.2).mp ((shift _ _ _ _ h.1).mp h.2)⟩
      · intro h
        have t := (ih j x.1).mpr h.1
        exact ⟨t, (shift _ _ _ _ t).mpr ((ih j x.2).mpr h.2)⟩

end LinearMatroid.RateCube
