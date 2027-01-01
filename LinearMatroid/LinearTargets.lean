import LinearMatroid.Repair

/-! From weak bit forecasts on random linear targets to basis prediction.
The proof uses the order only to keep the preferred feasible reply. -/
namespace LinearMatroid.LinearTargets
open Classical
noncomputable section

variable {T X : Type}

/-- Every sum of successful replies is exact after the tournament,
even if none of the summands has been identified as successful. -/
inductive Generated (plus : T → T → T) (zero : T) (good : T → Prop) : T → Prop
  | base : Generated plus zero good zero
  | seed {x} : good x → Generated plus zero good x
  | sum {x y} : Generated plus zero good x → Generated plus zero good y →
      Generated plus zero good (plus x y)

theorem combined (addT : T → T → T) (addX : X → X → X) (zero : T)
    (answer best : T → X) (pool : T → X → Prop)
    (empty : pool zero (answer zero))
    (linear : ∀ a b, answer (addT a b) = addX (answer a) (answer b))
    (join : ∀ a b u v, pool a u → pool b v → pool (addT a b) (addX u v))
    (choose : ∀ t, pool t (answer t) → best t = answer t)
    {t} (h : Generated addT zero (fun a => pool a (answer a)) t) :
    best t = answer t := by
  apply choose
  induction h with
  | base => exact empty
  | seed s => exact s
  | @sum a b _ _ left right => rw [linear]; exact join a b _ _ left right

/-- Every missed winner has a pattern vanishing on the intersection,
including when the reported subspace was chosen adaptively. -/
theorem missed (labels : List X) (winner guess : X → Prop)
    (U V : T → Prop) (answer best : T → X → Prop)
    (correct : ∀ t, U t → best t = answer t)
    (keep : ∀ t, V t → ∀ x, best t x → guess x) :
    sizeOfMask (fun x => winner x ∧ ¬ guess x) labels ≤
    sizeOfMask (fun x => winner x ∧ ∀ t, U t → V t → ¬ answer t x) labels := by
  unfold sizeOfMask
  induction labels with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have step (h : winner x ∧ ¬guess x) :
        winner x ∧ ∀ t, U t → V t → ¬answer t x := by
      refine ⟨h.1,fun t hu hv a => h.2 (keep t hv x ?_)⟩
      rwa [correct t hu]
    simp only [tally]
    split <;> split <;> grind

/-- Cauchy for the multiplicities of patterns in a small set. -/
theorem moments (xs : List Nat) :
    xs.sum * xs.sum ≤ xs.length * (xs.map (fun x => x*x)).sum := by
  have aux (a b : Nat) : 2*a*b*xs.sum ≤
      a*a*(xs.map (fun x => x*x)).sum + b*b*xs.length := by
    induction xs with
    | nil => simp
    | cons x t ih =>
      have half (u v : Nat) (h : u ≤ v) : 2*u*v ≤ u*u+v*v := by
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]; grind
      have sq : 2*(a*x)*b ≤ (a*x)*(a*x)+b*b := by
        rcases Nat.le_total (a*x) b with h|h
        · exact half _ _ h
        · have := half _ _ h
          grind
      simp only [List.sum_cons,List.length_cons,List.map_cons]
      grind
  cases h : xs.length with
  | zero => simp_all
  | succ k =>
    have e := aux xs.length xs.sum
    rw [← h]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < xs.length by omega)
    grind

/-- The maximum number missed on success has second moment
at most 2^(2c) times the expected collision count. -/
theorem enough (n r lossOnSuccess lossOnFailure : Nat)
    (rare : 192*lossOnFailure ≤ r) (risk : 192^2*lossOnSuccess^2 ≤ r^2)
    (rank : r ≤ n) : 96*(lossOnSuccess + lossOnFailure) ≤ n := by
  have h : 192*lossOnSuccess ≤ r := by
    apply Nat.le_of_not_lt
    intro b
    have := Nat.mul_lt_mul_of_lt_of_lt b b
    simp only [Nat.pow_two] at risk
    grind
  omega
end
end LinearMatroid.LinearTargets
