import LinearMatroid.HalfGroups

/-! Recover reciprocal group names without the hidden order, and use
one gap per group to price all incident edges. -/
namespace LinearMatroid.ReciprocalPrices

variable {W Y : Type} {E : W → Y → Prop} {a : W → Nat} {b : Y → Nat}
  {f : Y → W} {g : W → Y}

structure Valid (E : W → Y → Prop) (a : W → Nat) (b : Y → Nat)
    (f : Y → W) (g : W → Y) : Prop where
  forward : ∀ x y, E x y → a x < b y
  left : ∀ y, E (f y) y
  right : ∀ x, E x (g x)
  latest : ∀ x y, E x y → f y ≠ x → a x < a (f y)
  first : ∀ x y, E x y → g x ≠ y → b (g x) < b y

theorem decode (v : Valid E a b f g) (ys : List Y) (xs : List W)
    (F : Y → W) (G : W → Y) (N : Nat) (bound : ∀ x, a x ≤ N)
    (hf : ∀ y ∈ ys, E (F y) y) (hg : ∀ x ∈ xs, E x (G x))
    (m : (ys.map f).Perm (ys.map F)) (n : (xs.map g).Perm (xs.map G)) :
    ys.map f = ys.map F ∧ xs.map g = xs.map G := by
  refine ⟨HalfGroups.extrema ys (fun y x => E x y) f F (fun x => N - a x) ?_ hf m,
    HalfGroups.extrema xs E g G b (fun x _ => v.first x) hg n⟩
  intro y _ x e ne
  have := v.latest x y e ne
  have := bound (f y)
  omega

def walk (f : Y → W) (g : W → Y) : Nat → Y → Y
  | 0, y => y
  | k+1, y => walk f g k (g (f y))

theorem stable {i : Y} (fixed : g (f i) = i) (k : Nat) : walk f g k i = i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk, fixed, ih]

theorem weak (v : Valid E a b f g) {x y} (e : E x y) : a x ≤ a (f y) := by
  by_cases eq : f y = x
  · simp [eq]
  exact Nat.le_of_lt (v.latest x y e eq)

theorem terminal (v : Valid E a b f g) (k : Nat) (y : Y) (lt : b y < k) :
    g (f (walk f g k y)) = walk f g k y ∧
    a (f y) ≤ a (f (walk f g k y)) ∧ b (walk f g k y) ≤ b y := by
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    rw [walk]
    by_cases eq : g (f y) = y
    · rw [eq, stable eq]
      exact ⟨eq, Nat.le_refl _, Nat.le_refl _⟩
    have l := v.first _ _ (v.left y) eq
    obtain ⟨h,u,t⟩ := ih _ (by omega : b (g (f y)) < k)
    exact ⟨h, Nat.le_trans (weak v (v.right _)) u, Nat.le_trans t (Nat.le_of_lt l)⟩

variable {k : Nat}

theorem protects (v : Valid E a b f g) (bound : ∀ y, b y < k)
    (q : Y → Nat) (hit : ∀ z, g (f z) = z → a (f z) ≤ q z ∧ q z < b z)
    {x y} (e : E x y) :
    a x ≤ q (walk f g k y) ∧ q (walk f g k y) < b y := by
  obtain ⟨h,u,t⟩ := terminal v k y (bound y)
  obtain ⟨l,r⟩ := hit _ h
  have := weak v e
  omega

theorem prices (v : Valid E a b f g) (bound : ∀ y, b y < k)
    (q : Y → Nat) (hit : ∀ z, g (f z) = z → a (f z) ≤ q z ∧ q z < b z)
    (pick : W → Y) (adj : ∀ x, E x (pick x))
    (least : ∀ x y, E x y → q (walk f g k (pick x)) ≤ q (walk f g k y))
    {x y} (e : E x y) :
    a x ≤ q (walk f g k (pick x)) ∧
    q (walk f g k (pick x)) ≤ q (walk f g k y) ∧ q (walk f g k y) < b y :=
  ⟨(protects v bound q hit (adj x)).1, least x y e, (protects v bound q hit e).2⟩

theorem sameGroup (v : Valid E a b f g) (bound : ∀ y, b y < k)
    {x y z} (e : E x y) (same : walk f g k y = walk f g k z) : a x < b z := by
  have h := (terminal v k y (bound y)).2.1
  rw [same] at h
  have := weak v e
  have := (terminal v k z (bound z)).2.2
  have := v.forward _ _ (v.left (walk f g k z))
  omega

theorem precedence (v : Valid E a b f g) (bound : ∀ y, b y < k)
    {i y} (fixed : g (f i) = i) (e : E (f i) y) (ne : i ≠ walk f g k y) :
    a (f i) < a (f (walk f g k y)) := by
  have u := (terminal v k y (bound y)).2.1
  by_cases eq : f y = f i
  · cases k with
    | zero => have := bound y; omega
    | succ k => exact (ne (by rw [walk, eq, fixed, stable fixed])).elim
  exact Nat.lt_of_lt_of_le (v.latest _ _ e eq) u

/-- Each selected loser gained by a completion has a distinct charge
to an omitted winner or an exceptional endpoint. Amortise the two
budgets against the actual number of labels deleted. -/
theorem peelBudget (n removed omitted exceptional gained child : Nat)
    (size : removed ≤ n) (h₁ : 200 * omitted ≤ removed)
    (h₂ : 200 * exceptional ≤ removed) (matching : gained ≤ omitted + exceptional)
    (ih : 100 * child ≤ n - removed) :
    100 * (child + gained) ≤ n := by omega

end LinearMatroid.ReciprocalPrices
