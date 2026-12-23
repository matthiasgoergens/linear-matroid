import LinearMatroid.TwoPath
import LinearMatroid.TwoCompileHeap

/-! The six-batch path lemma, phrased directly in terms of labelled
operations on a heap. Only local labels enter the comparison hypothesis.
The input may itself be an arbitrary tree of destructive melds. -/
namespace LinearMatroid.TwoHeap
open Offline Two
open TwoCompile (cnt)

def Same (x y : Bags) :=
  x.rejected.Perm y.rejected ∧ x.live.Perm y.live ∧ x.accepted.Perm y.accepted

private theorem recover_count {w : Weight} (inj : injective w) (x : Nat) (xs : IDs) :
    (xs.map w).count (w x) = xs.count x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have h : w y = w x ↔ y = x := ⟨inj y x,fun e => by rw [e]⟩
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,h]

private theorem same_list {x y : IDs} {w : Weight} (inj : injective w)
    (h : ∀ i, cnt w i x = cnt w i y) : x.Perm y := by
  have p : (x.map w).Perm (y.map w) := Sync.perm_of_low h
  apply List.perm_iff_count.mpr
  intro z
  rw [←recover_count inj z x,←recover_count inj z y,p.count_eq]

/-- Equality of threshold responses entails equality of all three
labelled multisets. Even repeated input labels are allowed here. -/
theorem same_of_eval {s t : Tree} {w : Weight} (inj : injective w)
    (h : ∀ i, eval (cheap w i) s = eval (cheap w i) t) :
    Same (reference w s) (reference w t) := by
  simp only [evaluation,counts,TwoEndpoints.Counts.mk.injEq] at h
  exact ⟨same_list inj (fun i => (h i).2.1), same_list inj (fun i => (h i).2.2.1),
    same_list inj (fun i => (h i).2.2.2)⟩

/-- Attach a sequence of batches to an existing tree, bottom up. -/
def attach (t : Tree) (u : Path) : Tree :=
  u.foldl (fun a b => .batch a b.1 b.2.1 b.2.2) t

theorem eval_attach (f : Test) (t : Tree) (u : Path) :
    eval f (attach t u) = pathEval f u (eval f t) := by
  induction u generalizing t with
  | nil => rfl
  | cons b u ih =>
    exact ih (.batch t b.1 b.2.1 b.2.2)

theorem cost_attach (t : Tree) (u : Path) :
    cost (attach t u) = cost t + u.length := by
  induction u generalizing t with
  | nil => rfl
  | cons b u ih =>
    change cost (attach (.batch t b.1 b.2.1 b.2.2) u) = _
    rw [ih,cost,List.length_cons]
    omega

theorem ids_attach (t : Tree) (u : Path) :
    ids (attach t u) = ids t ++ u.flatMap Prod.fst := by
  induction u generalizing t with
  | nil => simp [attach]
  | cons b u ih =>
    change ids (attach (.batch t b.1 b.2.1 b.2.2) u) = _
    rw [ih,ids,List.flatMap_cons,List.append_assoc]

/-- Any tree of the stated live size may be supplied after choosing the
summary. Its priorities can be interleaved arbitrarily with the local ones.
Every label ends in the same bag, including labels already decided below. -/
theorem path_summary (u : Path) (s : Nat) (w : Weight)
    (nd : (u.flatMap Prod.fst).Nodup) (inj : injective w) :
    ∃ p : Tree, ∃ v : Path, size p = 0 ∧ cost p + v.length ≤ 6 ∧
      ∀ t : Tree, size t = s →
        cost (attach (.join t p) v) ≤ cost t + 6 ∧
        (ids (attach (.join t p) v)).Perm (ids (attach t u)) ∧
        ∀ z, injective z → agrees w z (u.flatMap Prod.fst) →
          Same (reference z (attach t u)) (reference z (attach (.join t p) v)) := by
  obtain ⟨p,v,zero,small,perm,h⟩ := summarize u s w nd inj
  refine ⟨p,v,zero,small,fun t sz => ⟨?_,?_,fun z hz agree => same_of_eval hz ?_⟩⟩
  · rw [cost_attach,cost]; omega
  · rw [ids_attach,ids_attach,ids,List.append_assoc]
    exact perm.append_left _
  · intro i
    rw [eval_attach,eval_attach,eval]
    exact h z agree i _ ((size_eq ..).trans sz) (sz ▸ live_le _ t)

/-- The input list can be chosen after the summary has been constructed.
Natural priorities may tie, with the common label order as tie-breaker.
No assumption is made on how incoming and local keys compare. -/
theorem path_bags (u : Path) (s : Nat) (w : Weight)
    (nd : (u.flatMap Prod.fst).Nodup) :
    ∃ p : Tree, ∃ v : Path, size p = 0 ∧ cost p + v.length ≤ 6 ∧
      ∀ q : IDs, q.length = s → ∀ z, agrees w z (u.flatMap Prod.fst) →
        let input := Tree.batch .nil q 0 0
        let key := Decision.encode (q ++ u.flatMap Prod.fst) z
        Same (reference key (attach input u)) (reference key (attach (.join input p) v)) := by
  obtain ⟨p,v,empty,small,h⟩ :=
    path_summary u s _ nd (Decision.strict (u.flatMap Prod.fst) w)
  refine ⟨p,v,empty,small,fun q len z agree => ?_⟩
  have sz : size (.batch .nil q 0 0) = s := by simp [Two.size,eval,act,len]
  apply (h _ sz).2.2 _ (Decision.strict _ _)
  intro x hx y hy
  rw [Decision.ordered w hx hy,
    Decision.ordered z (List.mem_append_right q hx) (List.mem_append_right q hy)]
  have f := agree x hx y hy
  have g := agree y hy x hx
  omega

end LinearMatroid.TwoHeap
