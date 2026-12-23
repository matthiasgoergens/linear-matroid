import LinearMatroid.Chain

/-! The converse compilation, including empty subtrees and failed pops.
In particular both children of every recursive solve are quota problems. -/
namespace LinearMatroid.MeldQuota
open Offline Forest Quota Chain

def merge : Shape → Shape → Shape
  | none, b => b
  | a, none => a
  | some a, some b => some (.join a b)

def quotas : Tree → Shape
  | .nil => none
  | .push a x => merge (some (.leaf x)) (quotas a)
  | .join a b => merge (quotas a) (quotas b)
  | .pop a => (quotas a).map (.cap (eval (fun _ => true) a - 1))

theorem labels_eq (s : Tree) : ids (tree (quotas s)) = ids s := by
  have m (a b : Shape) : ids (tree (merge a b)) = ids (tree a) ++ ids (tree b) := by
    cases a <;> cases b <;> simp [tree,merge,ids,compile]
  induction s with
  | nil => rfl
  | push a x ih => rw [quotas,m,ih]; rfl
  | join a b ia ib => simp [quotas,m,ia,ib,ids]
  | pop a ih =>
    rw [quotas,ids,← ih]
    cases quotas a <;> simp [tree,compile]

theorem eval_eq (s : Tree) (f : Test) : eval f (tree (quotas s)) = eval f s := by
  have m (f : Test) (a b : Shape) : eval f (tree (merge a b)) = eval f (tree a) + eval f (tree b) := by
    cases a <;> cases b <;> simp [tree,merge,eval,compile]
  induction s generalizing f with
  | nil => rfl
  | push a x ih => rw [quotas,m,ih]; simp [tree,compile,eval,Nat.add_comm]
  | join a b ia ib => simp [quotas,m,ia,ib,eval]
  | pop a ih =>
    rw [quotas,eval,← ih f,← ih (fun _ => true)]
    cases quotas a with
    | none => rfl
    | some q =>
      simp only [Option.map,tree,compile]
      have le := eval_le_all f (compile q)
      cases h : eval (fun _ => true) (compile q) with
      | zero => simp [pops]; omega
      | succ k => rw [show k+1-(k+1-1) = 1 by omega]; rfl

theorem exact_bags (s : Tree) (w : Weight) :
    Sync.Same (reference w (tree (quotas s))) (reference w s) := by
  have e (t : Nat) : Sync.low t (reference w (tree (quotas s))).live =
      Sync.low t (reference w s).live := by
    rw [(reference_counts ..).1,(reference_counts ..).1,eval_eq]
  refine ⟨Sync.perm_of_low e,Sync.perm_of_low fun t => ?_⟩
  have h := (reference_counts w (tree (quotas s)) t).2
  rw [labels_eq,e] at h
  exact Nat.add_left_cancel (h.trans (reference_counts w s t).2.symm)

theorem optimal_mask {s : Tree} {q : Hierarchy} (eq : quotas s = some q)
    {w : Weight} {a : Test} (nd : (ids s).Nodup) (inj : injective w)
    (ans : ∀ x ∈ ids s, a x = true ↔ won w s x) :
    Optimal q w ((ids s).filter a) := by
  have h := labels_eq s
  rw [eq,tree,ids_compile] at h
  rw [← h]
  apply optimal (by rwa [h]) inj
  rw [h]
  intro x hx
  have e : tree (quotas s) = compile q := by rw [eq]; rfl
  rw [← e,ans x hx]
  simp only [won,eval_eq]

end LinearMatroid.MeldQuota
