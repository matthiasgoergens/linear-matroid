import LinearMatroid.PivotCover

/-! A lower-tail charge for a random prefix. Each fixed disjoint mark can be
forced into the prefix while increasing the number of hits by at most one. -/
namespace LinearMatroid.CappedPivot
variable {α β : Type}

def hits (marks : List α) (test : α → β → Bool) (w : β) :=
  (marks.filter fun e => test e w).length

theorem swapSum (marks : List α) (worlds : List β) (p : α → β → Bool) :
    (marks.map fun e => (worlds.filter (p e)).length).sum =
    (worlds.map (hits marks p)).sum := by
  induction marks with
  | nil => induction worlds <;> simp_all [hits]
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction worlds with
    | nil => simp
    | cons w ws ih =>
      have a : hits (e :: es) p w = hits es p w + (if p e w then 1 else 0) := by
        cases h : p e w <;> simp [hits,h]
      simp only [List.map_cons,List.sum_cons,a,List.filter_cons]
      split <;> simp_all <;> omega

theorem marked (marks : List α) (worlds : List β) (test : α → β → Bool) (t : Nat)
    (s : Nat)
    (force : ∀ e ∈ marks,
      (worlds.filter (fun w => decide (hits marks test w ≤ t))).length ≤
      s * (worlds.filter (fun w => test e w && decide (hits marks test w ≤ t+1))).length) :
    marks.length * (worlds.filter (fun w => decide (hits marks test w ≤ t))).length ≤
    s * (worlds.length * (t+1)) := by
  let p := fun e w => test e w && decide (hits marks test w ≤ t+1)
  let z := (worlds.filter (fun w => decide (hits marks test w ≤ t))).length
  have aux (es : List α) (sub : es ⊆ marks) : es.length * z ≤
      s * (es.map fun e => (worlds.filter (p e)).length).sum := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_comm _ z]
      exact Nat.add_le_add (force e (sub (by simp))) (ih (fun _ h => sub (by simp [h])))
  have a := aux marks (List.Subset.refl _)
  rw [swapSum] at a
  refine Nat.le_trans a (Nat.mul_le_mul_left _ ?_)
  have one (w : β) : hits marks p w ≤ t+1 := by
    by_cases h : hits marks test w ≤ t+1
    · change (marks.filter fun e => test e w && decide (hits marks test w ≤ t+1)).length ≤ _
      simp [h]
      exact h
    · change (marks.filter fun e => test e w && decide (hits marks test w ≤ t+1)).length ≤ _
      simp [h]
      rw [List.filter_eq_nil_iff.mpr (by simp)]
      simp
  clear force a aux z
  induction worlds with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (t+1)]
    exact Nat.add_le_add (one w) ih

/-- Forcing the marked vertices into the sample: changing just this mark's
bit can increase the total number of hits by at most one. -/
theorem change (marks : List α) (nd : marks.Nodup) (test : α → β → Bool)
    (e : α) (u v : β) (same : ∀ f ∈ marks, f ≠ e → test f v = test f u) :
    hits marks test v ≤ hits marks test u + 1 := by
  induction marks with
  | nil => simp [hits]
  | cons f fs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    by_cases h : f = e
    · subst f
      have z : fs.filter (fun x => test x v) = fs.filter (fun x => test x u) :=
        List.filter_congr fun x hx => same x (by simp [hx]) (fun eq => a (eq ▸ hx))
      cases j : test e v <;> cases k : test e u <;> simp [hits,j,k,z] <;> omega
    · specialize ih b (fun x hx => same x (by simp [hx]))
      have z := same f (by simp) h
      cases j : test f u <;> simp [hits,z,j] at ih ⊢ <;> omega

/-- Each good sample is sent to a good-or-one-more sample hitting e.
At most s input samples have any particular image. -/
theorem forceBound [DecidableEq β] (marks : List α) (nd : marks.Nodup)
    (worlds : List β) (nw : worlds.Nodup) (test : α → β → Bool) (t s : Nat)
    (push : α → β → β)
    (valid : ∀ e ∈ marks, ∀ w ∈ worlds, push e w ∈ worlds ∧ test e (push e w) = true ∧
      ∀ f ∈ marks, f ≠ e → test f (push e w) = test f w)
    (fib : ∀ e ∈ marks, ∀ v ∈ worlds, (worlds.filter fun w => push e w == v).length ≤ s) :
    marks.length * (worlds.filter (fun w => decide (hits marks test w ≤ t))).length ≤
    s * (worlds.length * (t+1)) := by
  apply marked
  intro e he
  let good := worlds.filter (fun w => decide (hits marks test w ≤ t))
  let out := worlds.filter (fun w => test e w && decide (hits marks test w ≤ t+1))
  let pre := fun v => worlds.filter fun w => push e w == v
  have sub : good ⊆ out.flatMap pre := by
    intro w hw
    obtain ⟨m,k⟩ := List.mem_filter.mp hw
    obtain ⟨a,b,c⟩ := valid e he w m
    have l := change marks nd test e w (push e w) c
    have r := of_decide_eq_true k
    exact List.mem_flatMap.mpr ⟨push e w,List.mem_filter.mpr
      ⟨a,by simp [b,show hits marks test (push e w) ≤ t+1 by omega]⟩,by simp [pre,m]⟩
  have aux (vs : List β) (u : vs ⊆ worlds) : (vs.flatMap pre).length ≤ s * vs.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm _ s]
      exact Nat.add_le_add (fib e he v (u (by simp))) (ih (fun _ m => u (by simp [m])))
  exact Nat.le_trans (List.Nodup.length_le_of_subset (nw.filter _) sub)
    (aux out (fun _ m => (List.mem_filter.mp m).1))

end LinearMatroid.CappedPivot
