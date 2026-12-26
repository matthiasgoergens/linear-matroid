import LinearMatroid.Cover

/-! Local transport between two submodular greedy vectors. -/
namespace LinearMatroid.LocalTransport
variable {α : Type}

structure Table (α : Type) where
  f : Mask α → Int
  dr : ∀ x A B, Sub A B → f (add x B) + f A ≤ f (add x A) + f B

def marg (t : Table α) (A : Mask α) (x : α) := t.f (add x A) - t.f A

/-- The two changed coordinates transfer the same nonnegative mass. -/
theorem swap (t : Table α) (A : Mask α) (x y : α) :
    ∃ d : Int, 0 ≤ d ∧ marg t A x = marg t (add y A) x + d ∧
                            marg t A y = marg t (add x A) y + d := by
  have eq : add x (add y A) = add y (add x A) := by
    funext a; simp [add, or_left_comm]
  have := t.dr x A (add y A) (fun _ e => Or.inr e)
  refine ⟨marg t A x - marg t (add y A) x, ?_⟩
  unfold marg
  rw [eq] at *
  omega

def before (p : α → Nat) (i : Nat) : Mask α := fun a => p a < i
def delta (t : Table α) (p : α → Nat) (x : α) :=
  marg t (before p (p x)) x

/-- Every positive crossed square of two strict orders is inverted.
This version does not require that marginal increments be binary. -/
def rect (p q : α → Nat) (x y : α) : Mask α :=
  fun a => p a < p x ∨ q a < q y

def mass (t : Table α) (p q : α → Nat) (x y : α) :=
  marg t (rect p q x y) x - marg t (add y (rect p q x y)) x

theorem direction (t : Table α) (p q : α → Nat) (x y : α)
    (pos : 0 < mass t p q x y) : p x ≤ p y ∧ q y ≤ q x := by
  have dup (a : α) (A : Mask α) (h : A a) : add a A = A := by
    funext z
    exact propext ⟨fun e => e.elim (fun k => k.symm ▸ h) id, Or.inr⟩
  unfold mass marg at pos
  constructor
  · apply Classical.byContradiction; intro h
    rw [dup y _ (show rect p q x y y from Or.inl (by omega))] at pos
    omega
  · apply Classical.byContradiction; intro h
    have k : rect p q x y x := Or.inr (by omega)
    rw [dup x _ k, dup x (add y _) (Or.inr k)] at pos
    omega

def Flow (p q : α → Nat) (x y : α) := p x ≤ p y ∧ q y ≤ q x

inductive Route (p q : α → Nat) (x : α) : α → Prop
  | start : Route p q x x
  | step {y z} : Route p q x y → Flow p q y z → Route p q x z

theorem endpoints {p q : α → Nat} {x y : α} (h : Route p q x y)
    (a : p x ≠ p y) (b : q x ≠ q y) : p x < p y ∧ q y < q x := by
  have k : Flow p q x y := by
    clear a b
    induction h with
    | start => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | step _ f ih => exact ⟨Nat.le_trans ih.1 f.1, Nat.le_trans f.2 ih.2⟩
  unfold Flow at k
  omega

theorem transpose (t : Table α) (p q : α → Nat) (x y : α) :
    0 ≤ mass t p q x y ∧ mass t p q x y = mass t q p y x := by
  have eq : rect q p y x = rect p q x y := by funext a; exact propext or_comm
  obtain ⟨d,h,k,l⟩ := swap t (rect p q x y) x y
  unfold mass
  rw [eq]
  omega

structure Ordering (α : Type) where
  pos : α → Nat
  atPos : Nat → α
  n : Nat
  bound : ∀ x, pos x < n
  back : ∀ x, atPos (pos x) = x
  forth : ∀ i, i < n → pos (atPos i) = i

def row (t : Table α) (p : α → Nat) (q : Ordering α) (x : α) (k : Nat) :=
  ((List.range k).map (fun i => mass t p q.pos x (q.atPos i))).sum

theorem rowSum (t : Table α) (p : α → Nat) (q : Ordering α) (x : α) :
    row t p q x q.n = delta t p x := by
  let cut (k : Nat) : Mask α := fun a => p a < p x ∨ q.pos a < k
  have aux (k : Nat) (hk : k ≤ q.n) :
      row t p q x k = delta t p x - marg t (cut k) x := by
    induction k with
    | zero =>
      have eq : cut 0 = before p (p x) := by funext a; simp [cut, before]
      rw [eq]; simp [row, delta]
    | succ k ih =>
      have e : rect p q.pos x (q.atPos k) = cut k := by
        funext a; simp [rect, cut, q.forth k hk]
      have step : add (q.atPos k) (cut k) = cut (k+1) := by
        funext a
        have same : a = q.atPos k ↔ q.pos a = k :=
          ⟨fun h => h.symm ▸ q.forth k hk, fun h => by rw [← h, q.back]⟩
        simp only [add, cut, same]
        apply propext; omega
      have r : row t p q x (k+1) = row t p q x k + mass t p q.pos x (q.atPos k) := by
        simp [row, List.range_succ]
      rw [r, ih (by omega), mass, e, step]
      omega
  have done : add x (cut q.n) = cut q.n := by
    funext a
    exact propext ⟨fun _ => Or.inr (q.bound a), Or.inr⟩
  rw [aux _ (Nat.le_refl _), marg, done]; omega

end LinearMatroid.LocalTransport
