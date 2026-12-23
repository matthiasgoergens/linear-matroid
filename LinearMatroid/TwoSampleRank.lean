import LinearMatroid.TwoFacts

/-! Reading threshold counts from the actual labelled minimum deletions. -/
namespace LinearMatroid.Two
open Offline

private theorem change_bound (s : Tree) (v : Weight) (t : Nat) :
    let lo := eval (cheap v t) s
    let hi := eval (cheap v (t+1)) s
    lo.size = hi.size ∧ lo.live ≤ hi.live ∧ lo.rejected ≤ hi.rejected ∧
      hi.rejected + hi.live ≤ lo.rejected + lo.live + (ids s).countP (fun x => decide (v x = t)) := by
  induction s with
  | nil => simp [eval,ids]
  | join a b ia ib => simp only [eval,plus,ids,List.countP_append] at *; omega
  | batch a xs k j ih =>
    have e : xs.countP (cheap v (t+1)) = xs.countP (cheap v t) +
        xs.countP (fun x => decide (v x = t)) := by
      clear ih
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.countP_cons,cheap,decide_eq_true_eq] at *
        split <;> split <;> split <;> omega
    simp only [eval,act,ids,List.countP_append,e] at *
    omega

private theorem tree_jump (s : Tree) (v : Weight) (t : Nat) :
    let lo := (eval (cheap v t) s).rejected
    let hi := (eval (cheap v (t+1)) s).rejected
    lo ≤ hi ∧ hi ≤ lo + (ids s).countP (fun x => decide (v x = t)) := by
  have := change_bound s v t
  dsimp at *
  omega

private theorem single_rank {xs : List Nat} (nd : xs.Nodup)
    {w : Nat → Nat} (hw : ∀ x y, w x = w y → x = y) (t : Nat) :
    xs.countP (fun x => decide (w x = t)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.countP_cons]
    split
    next eq =>
      have e : w x = t := of_decide_eq_true eq
      have : xs.countP (fun y => decide (w y = t)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy ey
        exact nd.1 (hw x y (e.trans (of_decide_eq_true ey).symm) ▸ hy)
      omega
    next => exact ih nd.2

private theorem by_rank (xs : List Nat) (w : Nat → Nat) (ans : Nat → Bool) (t : Nat) :
    xs.countP (fun x => ans x && decide (w x < t+1)) =
      xs.countP (fun x => ans x && decide (w x < t)) +
      xs.countP (fun x => ans x && decide (w x = t)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, Bool.and_eq_true, decide_eq_true_eq, ih]
    cases ans x <;> simp <;> split <;> split <;> split <;> omega

private theorem no_arrivals (s : Tree) (v : Weight) : (eval (cheap v 0) s).rejected = 0 := by
  have z : cheap v 0 = fun _ => false := by funext x; simp [cheap]
  rw [z,zero_eval]

theorem histogram {s : Tree} {w : Nat → Nat} {ans : Nat → Bool}
    (nd : (ids s).Nodup) (hw : ∀ x y, w x = w y → x = y)
    (ha : ∀ x ∈ ids s, ans x = true ↔ hit w s x) (t : Nat) :
    (ids s).countP (fun x => ans x && decide (w x < t)) =
      (eval (cheap w t) s).rejected := by
  induction t with
  | zero => simp [no_arrivals]
  | succ t ih =>
    rw [by_rank, ih]
    have step := tree_jump s w t
    have upper := single_rank nd hw t
    by_cases win : (eval (cheap w t) s).rejected < (eval (cheap w (t+1)) s).rejected
    · have same : (ids s).countP (fun x => ans x && decide (w x = t)) =
          (ids s).countP (fun x => decide (w x = t)) := by
        apply List.countP_congr
        intro x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha x hx, hit]
        exact ⟨And.right, fun he => ⟨by rw [he]; exact win, he⟩⟩
      rw [same]
      omega
    · have none : (ids s).countP (fun x => ans x && decide (w x = t)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha x hx, hit]
        rintro ⟨hw', e⟩
        rw [e] at hw'
        exact win hw'
      rw [none]
      omega

private theorem bounding_rank (xs : List Nat) (w : Nat → Nat) :
    ∃ t, ∀ x ∈ xs, w x < t := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t+w a+1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := ht x h; omega

theorem rank_count {s : Tree} {v : Weight} {a : Test} (nd : (ids s).Nodup)
    (inj : injective v) (ans : ∀ x ∈ ids s, a x = true ↔ hit v s x) :
    (ids s).countP a = rank s := by
  obtain ⟨t,ht⟩ := bounding_rank (ids s) v
  calc
    _ = (ids s).countP (fun x => a x && decide (v x < t)) := by
      apply List.countP_congr
      intro x hx
      simp [ht x hx]
    _ = (eval (cheap v t) s).rejected := histogram nd inj ans t
    _ = _ := by
      unfold rank
      congr 1
      apply eq_on
      intro x hx
      simp [cheap, all, ht x hx]

end LinearMatroid.Two
