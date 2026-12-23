import LinearMatroid.Residual

namespace LinearMatroid.Residual

/-- No comparisons outside this word are needed to determine its winners. -/
theorem wins_agree {s : Word} {w v : Nat → Nat} {x : Nat}
    (h : ∀ a ∈ keys s, ∀ b ∈ keys s, w a ≤ w b ↔ v a ≤ v b)
    (hx : x ∈ keys s) : wins w s x ↔ wins v s x := by
  unfold wins
  have lo : run (below (w x) ∘ w) s = run (below (v x) ∘ v) s := by
    apply run_agree
    intro y hy
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, below, decide_eq_true_eq]
    have := h x hx y hy
    omega
  have hi : run (below (w x + 1) ∘ w) s = run (below (v x + 1) ∘ v) s := by
    apply run_agree
    intro y hy
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, below, decide_eq_true_eq]
    have := h y hy x hx
    omega
  rw [lo, hi]

/-- A threshold jump can never exceed the number of arrivals at its key.
This allows initial states which already differ by p−q. -/
private theorem threshold_jump (s : Word) (w : Nat → Nat) (t : Nat)
    {q p : Nat} (le : q ≤ p) :
    let lo := run (below t ∘ w) s q
    let hi := run (below (t+1) ∘ w) s p
    lo ≤ hi ∧ hi ≤ lo + (p-q) + (keys s).countP (fun x => decide (w x = t)) := by
  induction s generalizing q p with
  | nil => simp [run]; omega
  | cons a s ih =>
    cases a with
    | none =>
      have := ih (Nat.sub_le_sub_right le 1)
      simp only [run, keys_pop]
      omega
    | some x =>
      simp only [run, keys_insert, List.countP_cons, Function.comp_apply, below,
        decide_eq_true_eq]
      have := ih (q := q + if w x < t then 1 else 0)
        (p := p + if w x < t+1 then 1 else 0) (by split <;> split <;> omega)
      have hh : (p + if w x < t+1 then 1 else 0) - (q + if w x < t then 1 else 0) ≤
          p-q + if w x = t then 1 else 0 := by split <;> split <;> split <;> omega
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

private theorem no_arrivals (s : Word) (w : Nat → Nat) :
    run (below 0 ∘ w) s 0 = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp [run,below,ih]

/-- Telescoping the unit gaps identifies the **entire histogram** of the
winning occurrences, without sorting them or executing an auxiliary heap. -/
theorem rank_histogram {s : Word} {w : Nat → Nat} {ans : Nat → Bool}
    (nd : (keys s).Nodup) (hw : ∀ x y, w x = w y → x = y)
    (ha : ∀ x ∈ keys s, ans x = true ↔ wins w s x) (t : Nat) :
    (keys s).countP (fun x => ans x && decide (w x < t)) =
      run (below t ∘ w) s 0 := by
  induction t with
  | zero => simp [no_arrivals]
  | succ t ih =>
    rw [by_rank, ih]
    have step := threshold_jump s w t (Nat.le_refl 0)
    have upper := single_rank nd hw t
    by_cases win : run (below t ∘ w) s 0 < run (below (t+1) ∘ w) s 0
    · have same : (keys s).countP (fun x => ans x && decide (w x = t)) =
          (keys s).countP (fun x => decide (w x = t)) := by
        apply List.countP_congr
        intro x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha x hx, wins]
        exact ⟨And.right, fun he => ⟨by rw [he]; exact win, he⟩⟩
      rw [same]
      omega
    · have none : (keys s).countP (fun x => ans x && decide (w x = t)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha x hx, wins]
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

theorem rank_count {s : Word} {w : Nat → Nat} {ans : Nat → Bool}
    (nd : (keys s).Nodup) (hw : ∀ x y, w x = w y → x = y)
    (ha : ∀ x ∈ keys s, ans x = true ↔ wins w s x) :
    (keys s).countP ans = run (fun _ => true) s 0 := by
  obtain ⟨t, ht⟩ := bounding_rank (keys s) w
  calc
    _ = (keys s).countP (fun x => ans x && decide (w x < t)) := by
      apply List.countP_congr
      intro x hx
      simp [ht x hx]
    _ = run (below t ∘ w) s 0 := rank_histogram nd hw ha t
    _ = _ := by
      apply run_agree
      intro x hx
      simp [below, ht x hx]

end LinearMatroid.Residual
