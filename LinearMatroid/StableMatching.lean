import LinearMatroid.MatchingPilot

/-! Stability under removing unused vertices. Work on a fixed ambient
vertex type, and retain only the endpoints selected by each matching. -/
namespace LinearMatroid.StableMatching
open Classical Repair
noncomputable section
variable {V : Type}

def Stable (f : Mask V → Mask V) : Prop :=
  ∀ A B, Sub B A → Sub (f A) B → f B = f A

/-- The feasible sets here are endpoint sets. The objective may
rank them in any fixed strict order, including the order on lifted
transversal bases with the private labels of absent rows restored. -/
theorem optimum (f : Mask V → Mask V) (feasible : Mask V → Prop)
    (cost : Mask V → Nat)
    (valid : ∀ A, feasible (f A) ∧ Sub (f A) A)
    (best : ∀ A X, feasible X → Sub X A → X ≠ f A → cost (f A) < cost X) :
    Stable f := by
  intro A B ba keep
  by_cases e : f B = f A
  · exact e
  have := best A (f B) (valid B).1 (fun i h => ba i ((valid B).2 i h)) e
  have := best B (f A) (valid A).1 keep (Ne.symm e)
  omega

def rest (A X : Mask V) : Mask V := fun i => A i ∧ ¬X i

def seq (f g : Mask V → Mask V) (A : Mask V) : Mask V :=
  fun i => f A i ∨ g (rest A (f A)) i

/-- Run the next matcher on the vertices left by the first. -/
theorem compose {f g : Mask V → Mask V} (hf : Stable f) (hg : Stable g)
    (valid : ∀ A, Sub (g A) A) :
    Stable (seq f g) := by
  intro A B ba keep
  have eq := hf A B ba (fun i h => keep i (.inl h))
  have tail := hg (rest A (f A)) (rest B (f A))
    (fun i h => ⟨ba i h.1,h.2⟩)
    (by
      intro i hi
      refine ⟨keep i (.inr hi), ?_⟩
      exact (valid _ i hi).2)
  unfold seq
  rw [eq, tail]

def restrictTo (D : Mask V) (f : Mask V → Mask V) (A : Mask V) :=
  f (fun i => A i ∧ D i)

theorem restrictStable {f : Mask V → Mask V} (hf : Stable f)
    (valid : ∀ A, Sub (f A) A) (D : Mask V) : Stable (restrictTo D f) := by
  intro A B ba keep
  unfold restrictTo at *
  apply hf
  · exact fun i h => ⟨ba i h.1,h.2⟩
  · exact fun i h => ⟨keep i h,(valid _ i h).2⟩

/-- A pilot which covers every edge must select a reinserted
vertex if it had a free neighbour. -/
theorem hit {f : Mask V → Mask V} (hf : Stable f)
    (edge : V → V → Prop)
    (valid : ∀ A, Sub (f A) A)
    (cover : ∀ A i j, A i → A j → edge i j → f A i ∨ f A j)
    (A : Mask V) (i j : V) (hj : A j) (e : edge i j) (free : ¬f A j) :
    f (add i A) i := by
  apply Classical.byContradiction
  intro miss
  have same := hf (add i A) A (fun _ h => .inr h) (by
    intro x h
    rcases valid _ x h with eq | present
    · subst x; contradiction
    · exact present)
  have h := (cover (add i A) i j (.inl rfl) (.inr hj) e).resolve_left miss
  rw [same] at free
  exact free h

/-- Scale all expected counts to a common denominator. A leaf
cost of at most 2^h per label after h rounds suffices. -/
theorem ledger (k : Nat) (s : Nat → Nat)
    (step : ∀ j, 2*s (j+1) ≤ s j + 18*k) (h : Nat) :
    2^h * s h ≤ s 0 + 18*k*(2^h - 1) ∧
    ((List.range h).map s).sum + 2*s h ≤ 2*s 0 + 18*k*h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have p := Nat.mul_le_mul_left (2^h) (step h)
    have pos : 0 < 2^h := Nat.pow_pos (by decide)
    have u : 18*k*(2^h - 1) + 18*k = 18*k*2^h := by
      rw [← Nat.mul_succ]; congr 1; omega
    have v : 18*k*(2^(h+1) - 1) + 18*k = 18*k*2^(h+1) := by
      rw [← Nat.mul_succ]; congr 1; rw [Nat.pow_succ]; omega
    have := step h
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.pow_succ, Nat.mul_add, Nat.add_mul,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
    grind

end
end LinearMatroid.StableMatching
