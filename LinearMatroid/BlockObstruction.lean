import Std

/-! One restoration cannot realise many separated pairs across scales.
Count paths avoiding a forbidden child at every active vertex.
At an active vertex name the forbidden child last. -/
namespace LinearMatroid.BlockObstruction

/-- All clocks here are primary timestamps. -/
theorem clash {s t w : Nat → Nat} {x y : Nat}
    (arc : s x ≤ s y) (overlap : t y < w x)
    (restored : s x = w x) : s y ≠ t y := by omega

/-- A donor in any chunk after the first leaves a complete half-chunk
of integer coordinates strictly between its two boundaries. -/
theorem hole (base a q : Nat) (off : q < 2*a) :
    ∃ l, (l = base+a ∨ l = base+2*a) ∧
      base+q < l ∧ l+a ≤ base+2*a+q := by
  by_cases h : q < a
  · exact ⟨base+a,.inl rfl,by omega,by omega⟩
  · exact ⟨base+2*a,.inr rfl,by omega,by omega⟩

/-- Count leaves that see at least k active vertices without ever
taking a forbidden branch. The input word is the reversed path. -/
def survivors (d : Nat) (active : List Nat → Bool) :
    Nat → Nat → List Nat → Nat
  | 0, k, _ => if k = 0 then 1 else 0
  | h+1, k, p =>
    let a := (active p).toNat
    ((List.range (d-a)).map fun i => survivors d active h (k-a) (i::p)).sum

private theorem sumBound (xs : List Nat) (f : Nat → Nat) (k b : Nat)
    (ok : ∀ i, f i * k ≤ b) : (xs.map f).sum * k ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
    have := ok i
    omega

theorem tail (d : Nat) (_pos : 1 < d) (active : List Nat → Bool)
    (h k : Nat) (p : List Nat) :
    survivors d active h k p * d^k ≤ d^h * (d-1)^k := by
  induction h generalizing p k with
  | zero =>
    rw [survivors]
    split
    next hk => simp [hk]
    next => simp
  | succ h ih =>
    let a := (active p).toNat
    let f := fun i => survivors d active h (k-a) (i::p)
    have step := sumBound (List.range (d-a)) f (d^(k-a))
      (d^h * (d-1)^(k-a)) (fun i => ih (k-a) (i::p))
    rw [List.length_range] at step
    rw [survivors]
    change ((List.range (d-a)).map f).sum * d^k ≤ _
    rw [Nat.pow_succ d h]
    have bit : a = 0 ∨ a = 1 := by unfold a; cases active p <;> simp
    rcases bit with e|e
    · simp only [e,Nat.sub_zero] at step ⊢
      exact Nat.le_trans step (Nat.le_of_eq (by ac_rfl))
    cases k with
    | zero =>
      simp only [Nat.zero_sub,Nat.pow_zero,Nat.mul_one] at step ⊢
      exact Nat.le_trans step (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le d a))
        (Nat.le_of_eq (by ac_rfl)))
    | succ k =>
      rw [e,Nat.add_sub_cancel] at step
      rw [e]
      rw [Nat.pow_succ d k,Nat.pow_succ (d-1) k,← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right d step) (Nat.le_of_eq (by ac_rfl))

/-- Splitting by the first level at which a coordinate was used gives
at most h copies of the tail. Charge at most h uses per exceptional
coordinate and k per ordinary coordinate. -/
theorem aggregate (uses n h k bad : Nat)
    (split : uses ≤ n*k + h*bad)
    (small : h*bad ≤ n) : uses ≤ n*(k+1) := by
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- For many restored labels and many unchanged donors a mixing
relation supplies an arc. The choice of both sets may use s. -/
theorem sparseClash {α : Type} (s t w : α → Nat) (arc : α → α → Prop)
    (res kept : α → Prop)
    (mix : ∃ x y, res x ∧ kept y ∧ arc x y)
    (late : ∀ x, res x → s x = w x)
    (early : ∀ y, kept y → s y = t y)
    (cross : ∀ x y, res x → kept y → w x > t y)
    (mono : ∀ x y, arc x y → s x ≤ s y) : False := by
  obtain ⟨x,y,hx,hy,xy⟩ := mix
  have m := mono x y xy
  rw [late x hx, early y hy] at m
  exact Nat.not_lt_of_ge m (cross x y hx hy)

/-- A single anchor cannot change a clock downstream of a marker
already strictly above the anchor's true position. -/
theorem stopped (w t u : Nat) (covered : w < t) (prop : t ≤ u) :
    max u w = u := Nat.max_eq_left (by omega)

/-- Charge each exceptional donor at most once, and discard sparse
targets and sparse donors separately. -/
theorem sparseBudget (total changed fewX fewY many used m chunks fee : Nat)
    (parts : total ≤ changed + fewX + fewY + many)
    (x : fewX ≤ chunks*fee) (y : fewY ≤ chunks*fee)
    (z : many ≤ used*m) :
    total ≤ changed + 2*(chunks*fee) + used*m := by omega

end LinearMatroid.BlockObstruction
