import LinearMatroid.SplitPayload

namespace LinearMatroid.RootPacking
open scoped Classical

private theorem partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun y => !p y).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h] <;> omega

/-- Pick a representative of a large class, charge all its members, and
continue on the complement. This works even for lists with repetitions. -/
private theorem level {α : Type} (R : α → α → Prop) (eqv : Equivalence R)
    (H : Nat) (xs : List α) :
    ∃ reps : List α, reps.length * (H + 1) ≤ xs.length ∧
      ∀ x, H < (xs.filter fun y => decide (R x y)).length →
        ∃ v ∈ reps, R x v := by
  by_cases big : ∃ a, H < (xs.filter fun y => decide (R a y)).length
  · obtain ⟨a, ha⟩ := big
    let rest := xs.filter fun y => !decide (R a y)
    have total : (xs.filter fun y => decide (R a y)).length + rest.length = xs.length :=
      partition _ xs
    have shrink : rest.length < xs.length := by omega
    obtain ⟨reps, bound, cover⟩ := level R eqv H rest
    refine ⟨a :: reps, ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    intro x hx
    by_cases same : R x a
    · exact ⟨a, by simp, same⟩
    have keep : (rest.filter fun y => decide (R x y)) =
        (xs.filter fun y => decide (R x y)) := by
      unfold rest
      rw [List.filter_filter]
      congr 1
      funext y
      by_cases h : R x y
      · have ne : ¬ R a y := fun ay => same (eqv.trans h (eqv.symm ay))
        simp [h, ne]
      simp [h]
    obtain ⟨v, mem, rel⟩ := cover x (by rw [keep]; exact hx)
    exact ⟨v, List.mem_cons_of_mem _ mem, rel⟩
  exact ⟨[], by simp, fun x hx => (big ⟨x, hx⟩).elim⟩
termination_by xs.length
decreasing_by exact shrink

private theorem levels {n : Nat} (R : Nat → Fin n → Fin n → Prop)
    (eqv : ∀ d, Equivalence (R d)) (H k : Nat) :
    ∃ slots : List (Nat × Fin n), slots.length * (H + 1) ≤ k * n ∧
      ∀ d, d < k → ∀ x, H < ((List.finRange n).filter (fun y => decide (R d x y))).length →
        ∃ v, (d,v) ∈ slots ∧ R d x v := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
    obtain ⟨slots, bound, cover⟩ := ih
    obtain ⟨reps, cost, hit⟩ := level (R k) (eqv k) H (List.finRange n)
    rw [List.length_finRange] at cost
    refine ⟨slots ++ reps.map (Prod.mk k), ?_, ?_⟩
    · rw [List.length_append, List.length_map, Nat.add_mul, Nat.succ_mul]
      exact Nat.add_le_add bound cost
    intro d hd x hx
    by_cases last : d = k
    · subst d
      obtain ⟨v, mem, rel⟩ := hit x hx
      exact ⟨v, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v, mem, rfl⟩)), rel⟩
    obtain ⟨v, mem, rel⟩ := cover d (by omega) x hx
    exact ⟨v, List.mem_append.mpr (.inl mem), rel⟩

/-- One root per class of size greater than H fits in n slots across H levels. -/
theorem pack {n H : Nat} (R : Nat → Fin n → Fin n → Prop) (eqv : ∀ d, Equivalence (R d)) :
    ∃ slots : List (Nat × Fin n), slots.length ≤ n ∧
      ∀ d, d < H → ∀ x, H < ((List.finRange n).filter (fun y => decide (R d x y))).length →
        ∃ v, (d,v) ∈ slots ∧ R d x v := by
  obtain ⟨slots, bound, cover⟩ := levels R eqv H H
  refine ⟨slots, Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos H), cover⟩
  rw [Nat.mul_comm n]
  exact Nat.le_trans bound (Nat.mul_le_mul_right n (by omega))

end LinearMatroid.RootPacking
