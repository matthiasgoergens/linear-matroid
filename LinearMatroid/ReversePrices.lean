import LinearMatroid.CircuitPrices

namespace LinearMatroid.ReversePrices

private theorem greatest (P : Nat → Prop) (h : P 0) (t : Nat) :
    ∃ m, m ≤ t ∧ P m ∧ ∀ i, i ≤ t → P i → i ≤ m := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, h, fun _ hi _ => hi⟩
  | succ t ih =>
    by_cases e : P (t+1)
    · exact ⟨_, Nat.le_refl _, e, fun _ hi _ => hi⟩
    obtain ⟨m,a,b,c⟩ := ih
    refine ⟨m, by omega, b, fun i hi p => c i ?_ p⟩
    have : i ≠ t+1 := fun he => e (he ▸ p)
    omega

inductive Run (l u : Nat → Nat) : Nat → Nat → Prop where
  | one (i) : Run l u i 1
  | snoc {i j k} : Run l u i k → i < j → u j < l i → Run l u j (k+1)

/-- A bounded reverse run yields a partition into monotone price lists. -/
theorem prices (l u : Nat → Nat) (m t : Nat)
    (valid : ∀ i, i < m → l i ≤ u i)
    (bound : ∀ i k, i < m → Run l u i k → k ≤ t) :
    ∃ c p : Nat → Nat,
      (∀ i, i < m → 1 ≤ c i ∧ c i ≤ t ∧ l i ≤ p i ∧ p i ≤ u i) ∧
      ∀ i j, i ≤ j → j < m → c i = c j → p i ≤ p j := by
  let H := fun i => greatest (fun k => k = 0 ∨ Run l u i k) (.inl rfl) t
  let c := fun i => Classical.choose (H i)
  have hc (i) : c i ≤ t ∧ (c i = 0 ∨ Run l u i (c i)) ∧
      ∀ k, k ≤ t → k = 0 ∨ Run l u i k → k ≤ c i :=
    Classical.choose_spec (H i)
  have pos (i) (hi : i < m) : 1 ≤ c i :=
    (hc i).2.2 1 (bound i 1 hi (.one i)) (.inr (.one i))
  let Q := fun i v => v = 0 ∨ ∃ j, j ≤ i ∧ c j = c i ∧ v = l j
  have fits (i v) (hi : i < m) (q : Q i v) : v ≤ u i := by
    rcases q with rfl | ⟨j,h,e,rfl⟩
    · omega
    by_cases eq : j = i
    · exact eq ▸ valid j (by omega)
    apply Nat.le_of_not_gt
    intro bad
    have a := pos j (by omega)
    have r := (hc j).2.1.resolve_left (by omega)
    have s := Run.snoc r (show j < i by omega) bad
    have := (hc i).2.2 _ (bound i _ hi s) (.inr s)
    omega
  let M := fun i => greatest (Q i) (.inl rfl) (u i)
  let p := fun i => Classical.choose (M i)
  have hp (i) : p i ≤ u i ∧ Q i (p i) ∧ ∀ v, v ≤ u i → Q i v → v ≤ p i :=
    Classical.choose_spec (M i)
  refine ⟨c,p,fun i hi => ⟨pos i hi,(hc i).1,?_,(hp i).1⟩,?_⟩
  · exact (hp i).2.2 _ (valid i hi) (.inr ⟨i,Nat.le_refl _,rfl,rfl⟩)
  · intro i j h hj e
    have q : Q j (p i) := by
      rcases (hp i).2.1 with z | ⟨a,b,d,f⟩
      · exact .inl z
      exact .inr ⟨a,Nat.le_trans b h,d.trans e,f⟩
    exact (hp j).2.2 _ (fits j _ hj q) q

/-- Two rows in a reverse run have no off-diagonal incidences.
    a is the first position of a selected neighbour in the public extension. -/
theorem separate (N T : Nat → Nat → Prop) (l u r π a : Nat → Nat)
    (sub : ∀ i x, T i x → N i x)
    (low : ∀ i x, T i x → l i ≤ r x)
    (high : ∀ i x, N i x → r x ≤ u i)
    (first : ∀ i x, T i x → a i ≤ π x)
    (before : ∀ i x, N i x → ¬ T i x → π x < a i)
    (i j : Nat) (ord : a i ≤ a j) (rev : u j < l i) (x : Nat) :
    (T i x → ¬ N j x) ∧ (T j x → ¬ N i x) := by
  constructor
  · intro h g
    have := low i x h
    have := high j x g
    omega
  · intro h g
    have e : ¬ T i x := by
      intro d
      have := high j x (sub j x h)
      have := low i x d
      omega
    have := before i x g e
    have := first j x h
    omega

/-- The first mark of the earlier row and any label of the later star
    are incomparable in every relation respected by both orders. -/
theorem unseen (r π : Nat → Nat) (P : Nat → Nat → Prop)
    (hr : ∀ x y, P x y → r x < r y) (hp : ∀ x y, P x y → π x < π y)
    (a b x y : Nat) (ord : π a ≤ π b) (rev : r y < r a)
    (first : π b ≤ π x) (last : r x ≤ r y) :
    ¬ P a x ∧ ¬ P x a := by
  constructor
  · intro h
    have := hr a x h
    omega
  · intro h
    have := hp x a h
    omega

/-- Every run forces strictly decreasing prices on every feasible choice. -/
theorem decreasing {l u p : Nat → Nat} {i k m : Nat}
    (ok : ∀ j, j < m → l j ≤ p j ∧ p j ≤ u j)
    (run : Run l u i k) (hi : i < m) :
    ∃ f : Nat → Nat, f (k-1) = i ∧
      ∀ a b, a < b → b < k → f a < f b ∧ p (f b) < p (f a) := by
  induction run with
  | one i => exact ⟨fun _ => i,rfl,by intros; omega⟩
  | @snoc i j k prev ij gap ih =>
    have hk : 0 < k := by cases prev <;> omega
    obtain ⟨f,last,ord⟩ := ih (by omega)
    let g := fun a => if a = k then j else f a
    refine ⟨g,by simp [g],?_⟩
    intro a b ab bk
    have ga : g a = f a := ite_eq_right (by omega)
    rw [ga]
    by_cases h : b = k
    · subst b
      have gj : g k = j := ite_eq_left rfl
      rw [gj]
      have d := (ok j hi).2
      have e := (ok i (by omega)).1
      by_cases z : a = k-1
      · rw [z,last]
        omega
      have w := ord a (k-1) (by omega) (by omega)
      rw [last] at w
      omega
    · have gb : g b = f b := ite_eq_right h
      rw [gb]
      exact ord a b ab (by omega)

theorem packing (n rows used charge slack : Nat)
    (large : n ≤ 2 * rows) (stop : rows - used ≤ charge * used + slack) :
    n ≤ 2 * (charge + 1) * used + 2 * slack := by
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

end LinearMatroid.ReversePrices
