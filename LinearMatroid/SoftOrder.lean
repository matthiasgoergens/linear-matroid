import LinearMatroid.TwoCore

/-! Turning first reports in a soft-heap drain into a one-sided ordering. -/
namespace LinearMatroid.SoftOrder
open Offline

def Covers (xs ys : IDs) (w : Weight) (e : Nat) :=
  ys.Perm xs ∧ ∀ t : Nat, ∀ x ∈ xs, w x < t → x ∈ ys.take (xs.countP (cheap w t) + e)

/-- Insert xs and perform exactly xs.length successful extracts. Each
batch contains the labels reported for the first time at this extract,
in any order. The hard order serves only to state the specification.
The error e bounds outstanding excess at every prefix. -/
structure Drain (xs : IDs) (reports : List IDs) (w : Weight) (e : Nat) : Prop where
  steps : reports.length = xs.length
  distinct : reports.flatten.Nodup
  source : reports.flatten ⊆ xs
  hard : ∃ zs : IDs, zs.Perm xs ∧ zs.Pairwise (fun x y => w x ≤ w y) ∧
    ∀ i, i ≤ xs.length → zs.take i ⊆ (reports.take i).flatten
  excess : ∀ i, i ≤ xs.length → (reports.take i).flatten.length ≤ i+e

variable {xs ys : IDs} {w : Weight} {e : Nat} {reports : List IDs}

theorem Drain.perm (d : Drain xs reports w e) (nd : xs.Nodup) :
    reports.flatten.Perm xs := by
  obtain ⟨zs,p,_,h⟩ := d.hard
  have g := h xs.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_of_eq p.length_eq),
    List.take_of_length_le (Nat.le_of_eq d.steps)] at g
  exact (List.perm_ext_iff_of_nodup d.distinct nd).mpr
    (fun _ => ⟨fun a => d.source a,fun a => g (p.symm.subset a)⟩)

theorem Drain.prefix (d : Drain xs reports w e) (i : Nat) (hi : i ≤ xs.length) :
    (reports.take i).flatten ⊆ reports.flatten.take (i+e) := by
  have cut := congrArg List.flatten (List.take_append_drop i reports)
  rw [List.flatten_append] at cut
  rw [←cut,List.take_append,List.take_of_length_le (d.excess i hi)]
  exact fun _ h => List.mem_append_left _ h

theorem sorted_prefix (sort : ys.Pairwise (fun x y => w x ≤ w y)) (t : Nat)
    {x : Nat} (mem : x ∈ ys) (lt : w x < t) :
    x ∈ ys.take (ys.countP (cheap w t)) := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.pairwise_cons] at sort
    have h : w y < t := by
      rcases List.mem_cons.mp mem with rfl|h
      · exact lt
      · exact Nat.lt_of_le_of_lt (sort.1 _ h) lt
    rw [List.countP_cons,ite_eq_left (show cheap w t y = true from decide_eq_true h),
      List.take_succ_cons,List.mem_cons]
    exact (List.mem_cons.mp mem).imp_right (ih sort.2)

theorem Drain.covers (d : Drain xs reports w e) (nd : xs.Nodup) :
    Covers xs reports.flatten w e := by
  obtain ⟨zs,p,sort,h⟩ := d.hard
  refine ⟨d.perm nd,fun t x hx lt => ?_⟩
  have le := List.countP_le_length (l:=xs) (p:=cheap w t)
  have early := sorted_prefix sort t (p.symm.subset hx) lt
  rw [p.countP_eq] at early
  exact d.prefix _ le (h _ le early)

private theorem flatten_singles (l : IDs) :
    (l.map (fun x => [x])).flatten = l := by
  induction l <;> simp_all

/-- The exact heap is the special case of singleton batches with zero error. -/
theorem exact_drain (nd : xs.Nodup) (p : ys.Perm xs)
    (sort : ys.Pairwise (fun x y => w x ≤ w y)) :
    Drain xs (ys.map (fun x => [x])) w e := by
  refine ⟨by rw [List.length_map,p.length_eq],by rw [flatten_singles]; exact p.nodup_iff.mpr nd,
    by rw [flatten_singles]; exact p.subset,⟨ys,p,sort,fun i _ => ?_⟩,fun i _ => ?_⟩
  · rw [←List.map_take,flatten_singles]
    exact List.Subset.refl _
  · rw [←List.map_take,flatten_singles,List.length_take]; omega

theorem exact_covers (p : ys.Perm xs) (sort : ys.Pairwise (fun x y => w x ≤ w y)) :
    Covers xs ys w e := by
  refine ⟨p,fun t x hx lt => ?_⟩
  have early := sorted_prefix sort t (p.symm.subset hx) lt
  rw [p.countP_eq] at early
  have h := List.take_sublist (xs.countP (cheap w t)) (ys.take (xs.countP (cheap w t)+e))
  rw [List.take_take,Nat.min_eq_left (by omega)] at h
  exact h.subset early

end LinearMatroid.SoftOrder
