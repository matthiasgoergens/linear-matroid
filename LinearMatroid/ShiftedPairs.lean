import LinearMatroid.RestoreTest
import LinearMatroid.TriangularTest

/-! Shift the matching on a triangular support path. See SHIFTED_PAIRS.md. -/
namespace LinearMatroid.ShiftedPairs
open Classical SampleCut PairBudget RestoreTest
variable {α β : Type} (C : α → α → Prop)

/-- A matching with d forward steps and no forward shortcuts. -/
def Pattern (d : Nat) :=
  ∃ x y : Nat → α,
    (∀ i j, i < j → j ≤ d → x i ≠ x j ∧ y i ≠ y j) ∧
    (∀ i ≤ d, C (x i) (y i)) ∧ (∀ i < d, C (x i) (y (i+1))) ∧
    ∀ i j, i+1 < j → j ≤ d → ¬ C (x i) (y j)

/-- Walk backwards along strict off-diagonal edges. -/
def Back (a : α) (d : Nat) :=
  ∃ v : Nat → α, v 0 = a ∧ ∀ i < d, C (v (i+1)) (v i) ∧ v (i+1) ≠ v i

variable {C}

theorem shift (q : α → Nat) (diag : ∀ i, C i i)
    (tri : ∀ i j, C i j → i ≠ j → q i < q j) {a : α} {d : Nat}
    (path : Back C a (d+1)) : Pattern C d := by
  obtain ⟨v,_,h⟩ := path
  have dec (i j : Nat) (lt : i < j) (le : j ≤ d+1) : q (v j) < q (v i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨e,ne⟩ := h j (by omega)
      have := tri _ _ e ne
      by_cases eq : i = j
      · subst i; assumption
      have := ih (by omega) (by omega)
      omega
  have inj (i j : Nat) (lt : i < j) (le : j ≤ d+1) : v i ≠ v j := by
    have := dec i j lt le
    intro eq
    rw [eq] at this
    omega
  refine ⟨fun i => v (i+1),v,fun i j lt le => ⟨inj _ _ (by omega) (by omega),
    inj _ _ lt (by omega)⟩,fun i le => (h i (by omega)).1,fun i _ => diag _,?_⟩
  intro i j lt le e
  change C (v (i+1)) (v j) at e
  have := tri _ _ e (inj _ _ lt (by omega))
  have := dec _ _ lt (by omega)
  omega

private theorem append {a b : α} {d : Nat} (h : Back C a d) (e : C a b) (ne : a ≠ b) :
    Back C b (d+1) := by
  obtain ⟨v,rfl,t⟩ := h
  refine ⟨fun i => match i with | 0 => b | j+1 => v j,rfl,?_⟩
  intro i lt
  cases i with
  | zero => exact ⟨e,ne⟩
  | succ j => exact t j (by omega)

private theorem maxUpTo (P : Nat → Prop) (zero : P 0) (n : Nat) :
    ∃ m, m ≤ n ∧ P m ∧ ∀ j ≤ n, P j → j ≤ m := by
  induction n with
  | zero => exact ⟨0,by omega,zero,by intros; omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,by omega,h,by intros; omega⟩
    obtain ⟨m,le,p,best⟩ := ih
    refine ⟨m,by omega,p,?_⟩
    intro j jl pj
    by_cases eq : j = n+1
    · exact False.elim (h (eq ▸ pj))
    exact best j (by omega) pj

theorem layers (q : α → Nat) (diag : ∀ i, C i i)
    (tri : ∀ i j, C i j → i ≠ j → q i < q j) (d : Nat) (no : ¬ Pattern C d) :
    ∃ f : α → Nat, (∀ i, f i ≤ d) ∧ ∀ i j, C i j → i ≠ j → f i < f j := by
  have best (a : α) := maxUpTo (Back C a) ⟨fun _ => a,rfl,by intros; omega⟩ d
  let f := fun a => Classical.choose (best a)
  have h (a : α) : f a ≤ d ∧ Back C a (f a) ∧ ∀ j ≤ d, Back C a j → j ≤ f a :=
    Classical.choose_spec (best a)
  refine ⟨f,fun i => (h i).1,?_⟩
  intro i j e ne
  have longer := append (h i).2.1 e ne
  have le := (h i).1
  by_cases eq : f i = d
  · rw [eq] at longer
    exact False.elim (no (shift q diag tri longer))
  exact (h j).2.2 _ (by omega : f i + 1 ≤ d) longer

private theorem countLayers (xs : List α) (f : α → Nat) (d w : Nat)
    (le : ∀ i ∈ xs, f i ≤ d)
    (cap : ∀ j, (xs.filter (fun i => decide (f i = j))).length ≤ w) :
    xs.length ≤ (d+1)*w := by
  induction d generalizing xs with
  | zero =>
    have eq : xs.filter (fun i => decide (f i = 0)) = xs :=
      List.filter_eq_self.mpr (by intro i hi; simp; have := le i hi; omega)
    simpa [eq] using cap 0
  | succ d ih =>
    let ys := xs.filter (fun i => !(decide (f i = d+1)))
    have low := ih ys (by
      intro i h
      simp [ys] at h
      have := le i h.1
      omega) (by
      intro j
      exact Nat.le_trans (List.Sublist.length_le (List.Sublist.filter _
        (List.filter_sublist (p := fun i => !(decide (f i = d+1))) (l := xs)))) (cap j))
    have eq : (xs.filter (fun i => decide (f i = d+1))).length + ys.length = xs.length := by
      unfold ys
      clear low le cap
      induction xs with
      | nil => rfl
      | cons x xs ih' =>
        by_cases h : f x = d+1 <;> simp [h] at * <;> omega
    have := cap (d+1)
    rw [Nat.succ_mul (d+1)]
    omega

/-- The rank-test capacity is needed only on lists where both supports
are triangular in the specified p order, the second strictly so. -/
theorem loss (xs : List α) (cs : List β) (l r : α → β)
    (valid : ∀ i ∈ xs, l i ∈ cs ∧ r i ∈ cs ∧ l i ≠ r i)
    (q p : α → Nat) (diag : ∀ i, C i i)
    (tri : ∀ i j, C i j → i ≠ j → q i < q j)
    (D : α → α → Prop) (cross : ∀ i j, D i j → r i ≠ l j → p i < p j)
    (d w : Nat) (no : ¬ Pattern C d)
    (cap : ∀ ys : List α, ys.Sublist xs →
      (∀ i ∈ ys, ∀ j ∈ ys, C i j → i = j) →
      (∀ i ∈ ys, ∀ j ∈ ys, D i j → p i < p j) → ys.length ≤ w) :
    xs.length ≤ 4*((d+1)*w) := by
  obtain ⟨f,le,up⟩ := layers q diag tri d no
  let es := xs.map (fun i => (l i,r i))
  have v : ∀ a ∈ es, a.1 ∈ cs ∧ a.2 ∈ cs ∧ a.1 ≠ a.2 := by
    intro a ha
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp ha
    exact valid i m
  have test (S : Mask β) : selected es S ≤ (d+1)*w := by
    let keep := fun i => decide (S (l i) ∧ ¬ S (r i))
    have cnt (zs : List α) : selected (zs.map (fun i => (l i,r i))) S =
        (zs.filter keep).length := by
      induction zs with
      | nil => rfl
      | cons i zs ih =>
        by_cases h : S (l i) ∧ ¬ S (r i) <;>
          simp [selected,edge,ih,keep,h,Nat.add_comm] at *
    rw [show selected es S = _ from cnt xs]
    apply countLayers _ f d w (fun i _ => le i)
    intro j
    apply cap _ (List.filter_sublist.trans List.filter_sublist)
    · intro i hi a ha e
      simp at hi ha
      apply Classical.byContradiction; intro ne
      have := up i a e ne
      omega
    · intro i hi a ha e
      simp [keep] at hi ha
      exact cross i a e (fun eq => by grind)
  have z := RestoreTest.loss cs es 0 0 0 ((d+1)*w) v (by intro S; simpa using test S) (by decide)
  simpa [es] using z
end LinearMatroid.ShiftedPairs
