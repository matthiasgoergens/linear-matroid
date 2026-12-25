import LinearMatroid.SplitRun

/-!
Semantics of comparison programs, and the merge sort of `SplitRun.lean`.

`Prog.val lt p` is the result of `p` when comparisons are answered by
`lt`, and `Prog.cost lt p` the number of comparisons it asks.
`sort_spec`: `sortM` returns a sorted permutation and asks at most
`h * n` comparisons when `n ≤ 2 ^ h`.
-/
namespace LinearMatroid.Runnable

def Prog.val {α : Type} (lt : Nat → Nat → Bool) : Prog α → α
  | .ret a => a
  | .ask a b k => (k (lt a b)).val lt

def Prog.cost {α : Type} (lt : Nat → Nat → Bool) : Prog α → Nat
  | .ret _ => 0
  | .ask a b k => (k (lt a b)).cost lt + 1

section
variable {α β : Type} (lt : Nat → Nat → Bool)

theorem val_bind (p : Prog α) (f : α → Prog β) :
    (p >>= f).val lt = (f (p.val lt)).val lt := by
  show (p.bind f).val lt = _
  induction p with
  | ret a => rfl
  | ask a b k ih =>
    simp only [Prog.bind, Prog.val]
    exact ih _

theorem cost_bind (p : Prog α) (f : α → Prog β) :
    (p >>= f).cost lt = p.cost lt + (f (p.val lt)).cost lt := by
  show (p.bind f).cost lt = _
  induction p with
  | ret a => simp [Prog.bind, Prog.cost, Prog.val]
  | ask a b k ih =>
    simp only [Prog.bind, Prog.val, Prog.cost]
    rw [ih]
    omega

theorem val_pure (a : α) : (pure a : Prog α).val lt = a := rfl
theorem cost_pure (a : α) : (pure a : Prog α).cost lt = 0 := rfl
theorem val_less (a b : Nat) : (less a b).val lt = lt a b := rfl
theorem cost_less (a b : Nat) : (less a b).cost lt = 1 := rfl

end

variable (w : Nat → Nat) (lt : Nat → Nat → Bool)

theorem merge_spec (ord : ∀ x y, lt x y = decide (w x < w y)) :
    ∀ fuel a b, a.length + b.length ≤ fuel →
      a.Pairwise (fun x y => w x ≤ w y) → b.Pairwise (fun x y => w x ≤ w y) →
      ((mergeM fuel a b).val lt).Pairwise (fun x y => w x ≤ w y) ∧
      ((mergeM fuel a b).val lt).Perm (a ++ b) ∧
      (mergeM fuel a b).cost lt ≤ a.length + b.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hl _ _
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha hb
    simp [mergeM, val_pure, cost_pure]
  | succ fuel ih =>
    intro a b hl sa sb
    cases a with
    | nil =>
      simp only [mergeM, val_pure, cost_pure, List.nil_append]
      exact ⟨sb, List.Perm.refl _, Nat.zero_le _⟩
    | cons x a =>
      cases b with
      | nil =>
        simp only [mergeM, val_pure, cost_pure, List.append_nil]
        exact ⟨sa, List.Perm.refl _, Nat.zero_le _⟩
      | cons y b =>
        simp only [List.length_cons] at hl
        have sa' := List.pairwise_cons.mp sa
        have sb' := List.pairwise_cons.mp sb
        by_cases h : lt y x = true
        · have hw : w y < w x := by
            rw [ord] at h
            exact of_decide_eq_true h
          obtain ⟨p1, p2, p3⟩ := ih (x :: a) b (by simp only [List.length_cons]; omega) sa sb'.2
          simp only [mergeM, val_bind, cost_bind, val_less, cost_less, h, ↓reduceIte,
            val_pure, cost_pure]
          refine ⟨List.pairwise_cons.mpr ⟨?_, p1⟩, ?_, ?_⟩
          · intro z hz
            have hz' := p2.mem_iff.mp hz
            rcases List.mem_append.mp hz' with m | m
            · rcases List.mem_cons.mp m with e | e
              · subst e
                omega
              · have := sa'.1 z e
                omega
            · exact sb'.1 z m
          · exact (List.Perm.cons y p2).trans List.perm_middle.symm
          · simp only [List.length_cons] at p3 ⊢
            omega
        · have hw : ¬ w y < w x := by
            intro c
            apply h
            rw [ord]
            exact decide_eq_true c
          obtain ⟨p1, p2, p3⟩ := ih a (y :: b) (by simp only [List.length_cons]; omega) sa'.2 sb
          have h' : lt y x = false := by simpa using h
          simp only [mergeM, val_bind, cost_bind, val_less, cost_less, h', Bool.false_eq_true,
            ↓reduceIte, val_pure, cost_pure]
          refine ⟨List.pairwise_cons.mpr ⟨?_, p1⟩, ?_, ?_⟩
          · intro z hz
            have hz' := p2.mem_iff.mp hz
            rcases List.mem_append.mp hz' with m | m
            · exact sa'.1 z m
            · rcases List.mem_cons.mp m with e | e
              · subst e
                omega
              · have := sb'.1 z e
                omega
          · exact List.Perm.cons x p2
          · simp only [List.length_cons] at p3 ⊢
            omega

theorem sort_spec (ord : ∀ x y, lt x y = decide (w x < w y)) :
    ∀ fuel h xs, xs.length ≤ fuel → xs.length ≤ 2 ^ h →
      ((sortM fuel xs).val lt).Pairwise (fun x y => w x ≤ w y) ∧
      ((sortM fuel xs).val lt).Perm xs ∧
      (sortM fuel xs).cost lt ≤ h * xs.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro h xs hl _
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [sortM, val_pure, cost_pure]
  | succ fuel ih =>
    intro h xs hl hp
    by_cases small : xs.length ≤ 1
    · simp only [sortM, small, ↓reduceIte, val_pure, cost_pure]
      refine ⟨?_, List.Perm.refl _, Nat.zero_le _⟩
      cases xs with
      | nil => exact List.Pairwise.nil
      | cons x xs =>
        have : xs = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at small
          omega)
        subst this
        simp
    · cases h with
      | zero =>
        simp only [Nat.pow_zero] at hp
        omega
      | succ h =>
        rw [Nat.pow_succ] at hp
        have la : (xs.take (xs.length / 2)).length = xs.length / 2 := by
          rw [List.length_take]
          omega
        have lb : (xs.drop (xs.length / 2)).length = xs.length - xs.length / 2 :=
          List.length_drop
        obtain ⟨a1, a2, a3⟩ := ih h (xs.take (xs.length / 2)) (by omega) (by omega)
        obtain ⟨b1, b2, b3⟩ := ih h (xs.drop (xs.length / 2)) (by omega) (by omega)
        obtain ⟨m1, m2, m3⟩ := merge_spec w lt ord _ _ _ (Nat.le_refl _) a1 b1
        have ea := a2.length_eq
        have eb := b2.length_eq
        simp only [sortM, small, ↓reduceIte, val_bind, cost_bind]
        refine ⟨m1, ?_, ?_⟩
        · have := (m2.trans (List.Perm.append a2 b2))
          rw [List.take_append_drop] at this
          exact this
        · have e : (h + 1) * xs.length
              = h * (xs.take (xs.length / 2)).length + h * (xs.drop (xs.length / 2)).length
                + xs.length := by
            rw [Nat.succ_mul, ← Nat.mul_add, la, lb]
            congr 2
            omega
          rw [e]
          omega

end LinearMatroid.Runnable
