import LinearMatroid.HalfGroups
import LinearMatroid.OnlineMerge

/-! Compress the two maps defining a directed price graph, then
certify all directions inferred through that graph. See PRICE_ROUTES.md. -/
namespace LinearMatroid.PriceRoutes

variable {Y X : Type} (E : Y → X → Prop) (f : Y → X) (q : X → X)
  (a : Y → Nat) (b : X → Nat)

def options (x z : X) : Prop := ∃ y, E y x ∧ f y = z

theorem decode (ys : List Y) (xs : List X) (F : Y → X) (Q : X → X)
    (N : Nat) (bound : ∀ x, b x ≤ N)
    (lo : ∀ y x, E y x → f y ≠ x → b (f y) < b x)
    (hi : ∀ x z, options E f x z → q x ≠ z → b z < b (q x))
    (first : ∀ y ∈ ys, E y (F y))
    (second : ∀ x ∈ xs, options E f x (Q x))
    (m : (ys.map f).Perm (ys.map F)) (n : (xs.map q).Perm (xs.map Q)) :
    ys.map f = ys.map F ∧ xs.map q = xs.map Q := by
  refine ⟨HalfGroups.extrema ys E f F b (fun y _ => lo y) first m,
    HalfGroups.extrema xs (options E f) q Q (fun x => N - b x) ?_ second n⟩
  intro x _ z h ne
  have := hi x z h ne
  have := bound (q x)
  omega

inductive Path : X → X → Prop
  | stay (x : X) : Path x x
  | step {y x} : E y x → Path (f y) (q x)
  | join {u v w} : Path u v → Path v w → Path u w

structure Valid : Prop where
  oriented : ∀ y x, E y x → a y < b x
  chosen : ∀ y, E y (f y)
  low : ∀ y x, E y x → b (f y) ≤ b x
  attained : ∀ x, options E f x (q x)
  high : ∀ y x, E y x → b (f y) ≤ b (q x)

variable {E f q a b}

theorem ceiling (h : Valid E f q a b) (x : X) : b (q x) ≤ b x := by
  obtain ⟨y, hy, eq⟩ := h.attained x
  rw [← eq]
  exact h.low y x hy

theorem fixed (h : Valid E f q a b) (inj : ∀ u v, b u = b v → u = v)
    (y : Y) : q (f y) = f y :=
  inj _ _ (Nat.le_antisymm (ceiling h _) (h.high _ _ (h.chosen y)))

theorem mono (h : Valid E f q a b) {u v : X} (p : Path E f q u v) :
    b u ≤ b v := by
  induction p with
  | stay => exact Nat.le_refl _
  | step e => exact h.high _ _ e
  | join _ _ i j => exact Nat.le_trans i j

/-- A whole chain can serve as a separator. The two endpoints
need not use the same position on it. -/
theorem route (h : Valid E f q a b) {y : Y} {x u v : X}
    (left : Path E f q (f y) u) (middle : Path E f q u v)
    (right : Path E f q v (q x)) :
    a y < b u ∧ b u ≤ b v ∧ b v ≤ b x :=
  ⟨Nat.lt_of_lt_of_le (h.oriented _ _ (h.chosen y)) (mono h left),
   mono h middle, Nat.le_trans (mono h right) (ceiling h x)⟩

theorem forecast (l r L R w z p : Nat) (both : l ≤ w ∧ z ≤ r ∧ L ≤ w ∧ z ≤ R)
    (inside : w ≤ p ∧ p ≤ z) (fail : ¬ (l < L ∧ R < r)) :
    (L ≤ l ∧ l ≤ R) ∨ (L ≤ r ∧ r ≤ R) :=
  OnlineMerge.hit l r L R p (by omega) (by omega) fail

end LinearMatroid.PriceRoutes

namespace LinearMatroid.PriceRoutes
variable {Y X : Type} {E : Y → X → Prop} {f : Y → X} {q : X → X}

/-- A path stays in a region if any row choosing into it
also has the head of each of its arcs there. A column outside
cannot point back into the region when rows are confined. -/
theorem confined (S : X → Prop)
    (rows : ∀ y x, S (f y) → E y x → S x)
    (cols : ∀ y x, S (f y) → E y x → S (q x))
    (attained : ∀ x, options E f x (q x))
    {u x : X} (walk : Path E f q u (q x)) (start : S u) : S x := by
  have closed : ∀ {v w}, Path E f q v w → S v → S w := by
    intro v w p hp
    induction p with
    | stay => exact hp
    | step e => exact cols _ _ hp e
    | join _ _ i j => exact j (i hp)
  obtain ⟨y, hy, eq⟩ := attained x
  exact rows y x (eq.symm ▸ closed walk start) hy

/-- Charge the exceptional nodes by doubling at each tree level. -/
theorem jumpCost (depth d t : Nat) (ok : d ≤ depth) :
    2^d * (2^(depth-d) * t) = 2^depth * t := by
  rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le ok]

end LinearMatroid.PriceRoutes
