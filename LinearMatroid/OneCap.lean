import LinearMatroid.Cover

/-! One extra quota on incoming labels can hide an arbitrary old matroid.
Cardinalities use the free rank interface. -/
namespace LinearMatroid.OneCap
variable {α : Type}

def Mono (R : Rank α) := ∀ X Y, Sub X Y → R.r X ≤ R.r Y

/-- Higgs lift by k, followed by rank truncation at m. -/
def cap (L Q : Rank α) (k m : Nat) (mono : Mono L) (mq : Mono Q)
    (gap : ∀ X Y, Sub X Y → L.r X + Q.r Y ≤ L.r Y + Q.r X) : Rank α where
  r X := min m (min (L.r X) (Q.r X + k))
  zero := by simp [L.zero]
  step x X := by
    have := L.step x X
    have := Q.step x X
    omega
  diminish x X Y sub := by
    have := L.step x X
    have := Q.step x X
    have := L.step x Y
    have := Q.step x Y
    have := L.diminish x X Y sub
    have := Q.diminish x X Y sub
    have := mono X Y sub
    have := mq X Y sub
    have := gap X Y sub
    have := gap X (add x X) (fun _ h => Or.inr h)
    have := gap Y (add x Y) (fun _ h => Or.inr h)
    omega

/-- p old labels, g their core rank, u special and v ordinary incoming. -/
def value (m k p g u v : Nat) :=
  min m (min (p + u + v) (g + v + k))

variable {m k p g u v d : Nat}

/-- L free, Q the old core plus u loops and v free labels. -/
theorem formula (L Q : Rank α) (mono : Mono L) (mq : Mono Q)
    (gap : ∀ X Y, Sub X Y → L.r X + Q.r Y ≤ L.r Y + Q.r X)
    (X : Mask α) (hl : L.r X = p + u + v) (hq : Q.r X = g + v) :
    (cap L Q k m mono mq gap).r X = value m k p g u v := by
  simp [cap, value, hl, hq]

theorem bases (hk : k ≤ m) (full : g + k = m) :
    value m k m g 0 0 = m ∧ value m k 0 0 k (m-k) = m := by
  unfold value
  omega

theorem recover (le : g ≤ p) (room : g + k ≤ m) :
    value m k p g k 0 - value m k 0 0 k 0 = g := by
  unfold value
  omega

theorem residual (room : p ≤ m) (nullity : p ≤ g + k) :
    value m k p g u v - p = min (m-p) (v + min u (g+k-p)) := by
  unfold value
  omega

/-- The two selections reproduce the rank on every weight prefix. -/
theorem selection (le : g ≤ p) :
    value m k p g u v = min m (g + v + min k (p-g+u)) := by
  unfold value
  omega

/-- With d dummy old loops still unprocessed, even d-row queries
see only the uniform answer. -/
theorem blind (slack : p + d ≤ g + k) (small : u ≤ d) :
    value m k p g u v = min m (p+u+v) := by
  unfold value
  omega

theorem cleanup (full : g + k = m) :
    value m k p g u v = min m (p+u+v) := by
  unfold value
  omega

/-- Complement rank in the dual. g is the core rank on the old complement. -/
theorem dual (hk : k ≤ m) (hp : p ≤ m) (hu : u ≤ k) (hv : v ≤ m-k)
    (_bound : g ≤ m-k) (spans : m-k ≤ p+g) :
    p+u+v + value m k (m-p) g (k-u) (m-k-v) - m =
      value m (m-k) p (p+g-(m-k)) v u := by
  unfold value
  omega

/-- Inner padding. e original labels of rank b, a contractible dummies,
f deletable dummies. The original has size n and rank r. -/
theorem padding {e b a f n r : Nat} (rank : r ≤ n) (nullity : e+r ≤ b+n)
    (ha : a ≤ d) :
    let q := value (r+d) d e b a f
    (min d (e+a+f) ≤ q) ∧
    (q = r+d ∨ e+a+f+d ≤ q+(n+d-r)) := by
  simp only [value]
  omega

/-- Either side of the designated partition may supply the probes. -/
theorem invisible (hu : u ≤ k)
    (small : p ≤ d → g = p)
    (large : g + k = m ∨ p+d ≤ g+k)
    (probe : p ≤ d ∨ u ≤ d) :
    value m k p g u v = min m (p+u+v) := by
  rcases large with h|h
  · exact cleanup h
  rcases probe with hp|hu
  · rw [small hp]
    unfold value
    omega
  · exact blind h hu

/-- Dual core has the same two padding properties. Here g is measured
on the complement of the dual query of size p. -/
theorem dualPadding (hp : p ≤ m) (hk : k ≤ m) (hd : d ≤ m-k)
    (le : g ≤ m-p) (bound : g ≤ m-k) (spans : m-k ≤ p+g)
    (small : min d (m-p) ≤ g)
    (large : g+k = m ∨ m-p+d ≤ g+k) :
    let q := p+g-(m-k)
    (p ≤ d → q = p) ∧ (q+(m-k) = m ∨ p+d ≤ q+(m-k)) := by
  simp only
  omega

/-- Both orientations, including tests on complements. The two core
ranks are evaluated on complementary subsets of the old basis. -/
theorem fourCorners (hp : p ≤ m) (hk : k ≤ m) (hu : u ≤ k)
    (hv : v ≤ m-k) (hd : d ≤ m-k)
    (gp : g ≤ p) (large : g+k = m ∨ p+d ≤ g+k)
    (small : min d p ≤ g)
    (bound : g ≤ m-k) (spans : m-k ≤ (m-p)+g)
    (probe : p ≤ d ∨ u+v ≤ d ∨ m-p ≤ d ∨ m-(u+v) ≤ d) :
    value m k p g u v = min m (p+u+v) := by
  by_cases h : p ≤ d ∨ u ≤ d
  · exact invisible hu (by intro; omega) large h
  have a := dualPadding (p := m-p) (by omega) hk hd (by omega) bound spans
    (by omega) (by omega)
  have c := invisible (v := k-u) (u := m-k-v) (by omega : m-k-v ≤ m-k)
    a.1 a.2 (by omega)
  have e := dual hk (by omega : m-p ≤ m) (by omega : k-u ≤ k)
    (by omega : m-k-v ≤ m-k) bound spans
  rw [c] at e
  rw [show m-(m-p) = p by omega, show k-(k-u) = u by omega,
    show m-k-(m-k-v) = v by omega] at e
  unfold value at *
  omega

/-- A dependent nonspanning set spans every special label. -/
theorem spansSpecial (dep : value m k p g u v < p+u+v)
    (proper : value m k p g u v < m) :
    value m k p g (u+1) v = value m k p g u v := by
  unfold value at *
  omega

/-- Each ordinary incoming label in such a set is a coloop there. -/
theorem ordinaryColoop (proper : value m k p g u (v+1) < m) :
    value m k p g u (v+1) = value m k p g u v + 1 := by
  unfold value at *
  omega

/-- t is the best bound from nonempty proper cyclic flats, with
all special labels present and all ordinary incoming labels absent. -/
theorem anchors {t : Nat} (ind : k ≤ m) (low : k ≤ t)
    (core : g = min m (min (p+k) t) - k) (hu : u ≤ k) :
    min m (min (p+u+v) (t+v)) = value m k p g u v := by
  unfold value
  omega

end LinearMatroid.OneCap
