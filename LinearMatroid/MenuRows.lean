import LinearMatroid.LastBit

namespace LinearMatroid.MenuRows
open LastBit

/-- A report pays one point per bit minus twelve per wrong bit.
A good report has error fraction at most 1/48. Above 1/12,
the acceptance probability drops by a factor at most 44/47
per additional successful check relative to the good lower bound. -/
theorem checkScore (err accept goodFloor badCeil : Rat)
    (range : 0 ≤ err ∧ err ≤ 1) (prob : 0 ≤ accept)
    (ceiling : 0 ≤ badCeil)
    (pass : 48*err ≤ 1 → goodFloor ≤ accept)
    (fail : 1 < 12*err → accept ≤ badCeil) :
    (if 48*err ≤ 1 then 3*goodFloor else 0) ≤
      4*((1-12*err)*accept + 11*badCeil) := by
  split
  next h =>
    have := Rat.mul_nonneg (show 0 ≤ 1-48*err by grind) prob
    grind
  next =>
    by_cases h : 1 < 12*err
    · have := Rat.mul_nonneg (show 0 ≤ 1-err by grind) prob
      grind
    · have := Rat.mul_nonneg (show 0 ≤ 1-12*err by grind) prob
      grind

variable {α β : Type} {ok : α → β → Bool}

/-- Disjoint pairs share one mask each. Different pairs may use
different masks, including when they come from the same leaf. -/
theorem menu (bs : List β) (xs : List α) :
    ∃ k, Packing ok xs k ∧
      (xs.filter (fun x => bs.any (ok x))).length ≤ bs.length + 2*k := by
  induction bs generalizing xs with
  | nil =>
    have zero (ys : List α) : Packing ok ys 0 := by
      induction ys with
      | nil => exact .empty
      | cons x _ ih => exact .skip x ih
    exact ⟨0, zero xs, by simp⟩
  | cons b bs ih =>
    let p := fun x => ok x b
    obtain ⟨i,a,u⟩ := LastBit.same (ok := ok) b (xs.filter p)
    obtain ⟨j,c,v⟩ := ih (xs.filter (fun x => !p x))
    refine ⟨i+j, .perm (List.filter_append_perm p xs) (join a c), ?_⟩
    have count : (xs.filter (fun x => (b::bs).any (ok x))).length =
        ((xs.filter p).filter p).length +
        ((xs.filter (fun x => !p x)).filter (fun x => bs.any (ok x))).length := by
      clear a c u v
      induction xs with
      | nil => rfl
      | cons x xs hx =>
        cases h : ok x b <;> cases g : bs.any (ok x) <;>
          simp [p, h, g] at * <;> omega
    change ((xs.filter p).filter p).length ≤ _ at u
    rw [count, List.length_cons]
    omega

theorem extractMenus (t : Tree α (List β)) (m : Nat) (xs : List α) (bound : ∀ x ∈ xs, (run t x).length ≤ m) :
    ∃ k, Packing ok xs k ∧
      (xs.filter (fun x => (run t x).any (ok x))).length ≤ leaves t * m + 2*k := by
  induction t generalizing xs with
  | stop b =>
    cases xs with
    | nil => exact ⟨0, .empty, by simp⟩
    | cons x xs =>
      obtain ⟨k,a,h⟩ := menu (ok := ok) b (x::xs)
      have hb : b.length ≤ m := bound x (by simp)
      exact ⟨k,a, by simp only [run, leaves, Nat.one_mul]; omega⟩
  | ask q l r il ir =>
    obtain ⟨i,a,u⟩ := il (xs.filter q) (by
      intro x h
      obtain ⟨mem,e⟩ := List.mem_filter.mp h
      simpa [run,e] using bound x mem)
    obtain ⟨j,b,v⟩ := ir (xs.filter (fun x => !q x)) (by
      intro x h
      obtain ⟨mem,e⟩ := List.mem_filter.mp h
      simp at e
      simpa [run,e] using bound x mem)
    refine ⟨i+j, .perm (List.filter_append_perm q xs) (join a b), ?_⟩
    have count : (xs.filter (fun x => (run (.ask q l r) x).any (ok x))).length =
        ((xs.filter q).filter (fun x => (run l x).any (ok x))).length +
        ((xs.filter (fun x => !q x)).filter (fun x => (run r x).any (ok x))).length := by
      clear a b u v bound
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases h : q x <;> simp only [List.filter_cons, run, h, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at * <;> split <;>
          simp_all <;> omega
    rw [count, leaves, Nat.add_mul]
    omega

end LinearMatroid.MenuRows
