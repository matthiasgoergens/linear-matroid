import LinearMatroid.Forest

/-! Labelled semantics and finite materialisation for a subtree. -/
namespace LinearMatroid.Forest
open Offline Residual

theorem eval_on_ids {f g : Test} {s : Tree}
    (h : ∀ x ∈ ids s, f x = g x) : eval f s = eval g s := by
  induction s with
  | nil => rfl
  | join a b ia ib =>
    simp only [eval]
    rw [ia (fun x hx => h x (List.mem_append_left _ hx)),
      ib (fun x hx => h x (List.mem_append_right _ hx))]
  | push a x ih =>
    simp only [ids, List.forall_mem_cons] at h
    rw [eval, eval, ih h.2, h.1]
  | pop a ih => rw [eval, eval, ih h]

theorem won_agree {s : Tree} {v w : Weight} {x : Nat}
    (h : agrees v w (ids s)) (hx : x ∈ ids s) : won v s x ↔ won w s x := by
  have lo : eval (cheap v (v x)) s = eval (cheap w (w x)) s := by
    apply eval_on_ids
    intro y hy
    apply Bool.eq_iff_iff.mpr
    simp only [cheap, decide_eq_true_eq]
    have := h x hx y hy
    omega
  have hi : eval (cheap v (v x+1)) s = eval (cheap w (w x+1)) s := by
    apply eval_on_ids
    intro y hy
    apply Bool.eq_iff_iff.mpr
    simp only [cheap, decide_eq_true_eq]
    have := h y hy x hx
    omega
  simp only [won, lo, hi]

private theorem tree_jump (s : Tree) (v : Weight) (t : Nat) :
    let lo := eval (cheap v t) s
    let hi := eval (cheap v (t+1)) s
    lo ≤ hi ∧ hi ≤ lo + (ids s).countP (fun x => decide (v x = t)) := by
  induction s with
  | nil => simp [eval, ids]
  | pop a ih => simp only [eval, ids]; omega
  | join a b ia ib =>
    simp only [eval, ids, List.countP_append]
    omega
  | push a x ih =>
    simp only [eval, ids, List.countP_cons, cheap, decide_eq_true_eq] at *
    split <;> split <;> split <;> omega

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

private theorem no_arrivals (s : Tree) (v : Weight) :
    eval (cheap v 0) s = 0 := by
  induction s <;> simp_all [eval, cheap]

theorem forest_histogram {s : Tree} {w : Nat → Nat} {ans : Nat → Bool}
    (nd : (ids s).Nodup) (hw : ∀ x y, w x = w y → x = y)
    (ha : ∀ x ∈ ids s, ans x = true ↔ won w s x) (t : Nat) :
    (ids s).countP (fun x => ans x && decide (w x < t)) =
      eval (cheap w t) s := by
  induction t with
  | zero => simp [no_arrivals]
  | succ t ih =>
    rw [by_rank, ih]
    have step := tree_jump s w t
    have upper := single_rank nd hw t
    by_cases win : eval (cheap w t) s < eval (cheap w (t+1)) s
    · have same : (ids s).countP (fun x => ans x && decide (w x = t)) =
          (ids s).countP (fun x => decide (w x = t)) := by
        apply List.countP_congr
        intro x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha x hx, won]
        exact ⟨And.right, fun he => ⟨by rw [he]; exact win, he⟩⟩
      rw [same]
      omega
    · have none : (ids s).countP (fun x => ans x && decide (w x = t)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq, ha x hx, won]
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
    (inj : injective v) (ans : ∀ x ∈ ids s, a x = true ↔ won v s x) :
    (ids s).countP a = eval (fun _ => true) s := by
  obtain ⟨t,ht⟩ := bounding_rank (ids s) v
  calc
    _ = (ids s).countP (fun x => a x && decide (v x < t)) := by
      apply List.countP_congr
      intro x hx
      simp [ht x hx]
    _ = eval (cheap v t) s := forest_histogram nd inj ans t
    _ = _ := by
      apply eval_on_ids
      intro x hx
      simp [cheap, ht x hx]

theorem splitTree (s : Tree) (nd : (ids s).Nodup) (w : Weight) (_inj : injective w) :
    ∃ d f : IDs, (d ++ f).Perm (ids s) ∧
      ∀ v, injective v → agrees w v (ids s) → ∀ t,
        f.countP (cheap v t) = eval (cheap v t) s := by
  let a : Test := fun x => decide (eval (cheap w (w x)) s < eval (cheap w (w x+1)) s)
  let F := (ids s).filter a
  let D := (ids s).filter (fun x => !a x)
  refine ⟨D, F, List.perm_append_comm.trans (List.filter_append_perm a (ids s)), ?_⟩
  intro v inj h t
  have hv : ∀ x ∈ ids s, a x = true ↔ won v s x := by
    intro x hx
    exact decide_eq_true_iff.trans (won_agree h hx)
  rw [← forest_histogram nd inj hv t]
  unfold F
  rw [List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [cheap, Bool.and_comm]

theorem materialize (s : Tree) (nd : (ids s).Nodup) (w : Weight) (inj : injective w) :
    ∃ u : Word, (keys u).Perm (ids s) ∧
      ∀ v, injective v → agrees w v (ids s) → ∀ t,
        run (cheap v t) u 0 = eval (cheap v t) s := by
  obtain ⟨D,F,perm,h⟩ := splitTree s nd w inj
  refine ⟨batch D D.length ++ batch F 0, ?_, ?_⟩
  · rw [keys_append, keys_batch, keys_batch]
    exact perm
  intro v hv ag t
  rw [run_append, run_batch, run_batch, Nat.sub_zero, Nat.zero_add,
    Nat.sub_eq_zero_of_le List.countP_le_length, Nat.zero_add, h v hv ag]

end LinearMatroid.Forest

namespace LinearMatroid.Forest
open Offline Residual

/-- Exact ranked-occurrence semantics. Meld consumes both child heaps.
A pop on empty changes neither the survivors nor the deleted bag. -/
def reference (w : Weight) : Tree → Sync.Contents
  | .nil => ⟨[], []⟩
  | .join a b =>
    let x := reference w a
    let y := reference w b
    ⟨x.live ++ y.live, x.deleted ++ y.deleted⟩
  | .push a x => Sync.step (reference w a) (.ins (w x))
  | .pop a => Sync.step (reference w a) .pop

theorem reference_counts (w : Weight) (s : Tree) (t : Nat) :
    Sync.low t (reference w s).live = eval (cheap w t) s ∧
    Sync.low t (reference w s).live + Sync.low t (reference w s).deleted =
      Sync.low t ((ids s).map w) := by
  induction s with
  | nil => simp [reference, eval, ids]
  | join a b ia ib =>
    simp only [reference, eval, ids, List.map_append, Sync.low_app]
    omega
  | push a x ih =>
    simp only [reference, eval, ids, Sync.step, List.map_cons, Sync.low_cons, cheap,
      decide_eq_true_eq] at *
    omega
  | pop a ih =>
    have h := Sync.low_cut (reference w a).live 1 t
    simp only [reference, eval, ids, Sync.step, Sync.low_app]
    omega

theorem won_live (w : Weight) (s : Tree) (x : Nat) :
    won w s x ↔ w x ∈ (reference w s).live := by
  rw [won, ← (reference_counts w s (w x)).1, ← (reference_counts w s (w x+1)).1,
    Sync.low_succ, ← List.count_pos_iff]
  omega

def result (w : Weight) (s : Tree) (a : Test) : Sync.Contents :=
  ⟨((ids s).filter a).map w, ((ids s).filter (fun x => !a x)).map w⟩

theorem result_correct {s : Tree} {v : Weight} {a : Test} (nd : (ids s).Nodup)
    (inj : injective v) (ans : ∀ x ∈ ids s, a x = true ↔ won v s x) :
    Sync.Same (result v s a) (reference v s) := by
  have live (t : Nat) : Sync.low t (result v s a).live =
      Sync.low t (reference v s).live := by
    rw [(reference_counts v s t).1, ← forest_histogram nd inj ans]
    change (((ids s).filter a).map v |>.filter (· < t)).length = _
    rw [← List.countP_eq_length_filter, List.countP_map, List.countP_filter]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply, Bool.and_comm]
  refine ⟨Sync.perm_of_low live, Sync.perm_of_low ?_⟩
  intro t
  have part : ((result v s a).live ++ (result v s a).deleted).Perm ((ids s).map v) := by
    simpa only [result, List.map_append] using (List.filter_append_perm a (ids s)).map v
  have h := Sync.low_perm part t
  rw [Sync.low_app, live, ← (reference_counts v s t).2] at h
  omega

end LinearMatroid.Forest
