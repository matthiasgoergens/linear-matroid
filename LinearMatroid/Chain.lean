import LinearMatroid.Decision

/-!
# Raw heap words as nested prefix quotas

The left-to-right construction receives operation tags and occurrence IDs
only. A push extends the prefix by a singleton. Each pop caps the current
prefix by its new occupancy. A pop on empty leaves the occupancy at zero.
-/
namespace LinearMatroid.Chain
open Offline Residual Quota Forest

abbrev Shape := Option Hierarchy

def tree : Shape → Tree
  | none => .nil
  | some h => compile h

/-- Quotas are totally nested. The only allowed joins append a singleton. -/
def Nested : Hierarchy → Prop
  | .leaf _ => True
  | .cap _ a => Nested a
  | .join a (.leaf _) => Nested a
  | .join _ _ => False

def ChainShape : Shape → Prop
  | none => True
  | some h => Nested h

structure State where
  shape : Shape
  size : Nat

def step (s : State) : Option Nat → State
  | some x =>
    let h := match s.shape with
      | none => Hierarchy.leaf x
      | some a => Hierarchy.join a (.leaf x)
    ⟨some h, s.size+1⟩
  | none => ⟨s.shape.map (.cap (s.size-1)), s.size-1⟩

def build (s : Word) : Shape := (s.foldl step ⟨none, 0⟩).shape

private def Valid (s : State) : Prop :=
  eval (fun _ => true) (tree s.shape) = s.size

theorem eval_le_all (f : Test) (s : Tree) :
    eval f s ≤ eval (fun _ => true) s := by
  induction s with
  | nil => exact Nat.le_refl _
  | join a b ia ib => exact Nat.add_le_add ia ib
  | push a x ih => simp only [eval]; split <;> simp <;> omega
  | pop a ih => exact Nat.sub_le_sub_right ih _

private theorem step_eval (f : Test) (s : State) (ok : Valid s) (op : Option Nat) :
    eval f (tree (step s op).shape) = run f [op] (eval f (tree s.shape)) := by
  rcases s with ⟨_|a,n⟩ <;> cases op <;>
    simp only [step, Option.map, tree, compile, eval, run, Nat.zero_add]
  have hn : eval (fun _ => true) (compile a) = n := ok
  have hu := eval_le_all f (compile a)
  cases n with
  | zero =>
    rw [hn]
    simp [pops]
    omega
  | succ n =>
    rw [hn, show n+1-(n+1-1) = 1 by omega]
    rfl

private theorem step_valid (s : State) (ok : Valid s) (op : Option Nat) :
    Valid (step s op) := by
  unfold Valid
  rw [step_eval _ s ok, show eval (fun _ => true) (tree s.shape) = s.size from ok]
  cases op <;> rfl

private theorem fold_eval (f : Test) (s : State) (ok : Valid s) (w : Word) :
    eval f (tree (w.foldl step s).shape) = run f w (eval f (tree s.shape)) := by
  induction w generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, ih _ (step_valid s ok op), step_eval _ s ok]
    cases op <;> rfl

theorem eval_build (f : Test) (s : Word) :
    eval f (tree (build s)) = run f s 0 :=
  fold_eval f ⟨none, 0⟩ rfl s

private theorem step_ids (s : State) (op : Option Nat) :
    ids (tree (step s op).shape) = ids (tree s.shape) ++ keys [op] := by
  rcases s with ⟨_|a,n⟩ <;> cases op <;> simp [tree, step, labels, ids]

private theorem fold_ids (s : State) (w : Word) :
    ids (tree (w.foldl step s).shape) = ids (tree s.shape) ++ keys w := by
  induction w generalizing s with
  | nil => simp
  | cons op ops ih =>
    rw [List.foldl_cons, ih, step_ids, List.append_assoc]
    cases op <;> rfl

@[simp] theorem ids_build (s : Word) : ids (tree (build s)) = keys s :=
  fold_ids ⟨none, 0⟩ s

theorem empty_iff (s : Word) : build s = none ↔ keys s = [] := by
  rw [← ids_build]
  cases build s with
  | none => simp [tree, ids]
  | some h =>
    have ne (q : Hierarchy) : labels q ≠ [] := by
      induction q <;> simp_all [labels]
    simp [tree, ne h]

private theorem fold_chain (s : State) (h : ChainShape s.shape) (w : Word) :
    ChainShape (w.foldl step s).shape := by
  induction w generalizing s with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    rcases s with ⟨_|a,n⟩ <;> cases op <;> simp_all [step, ChainShape, Nested]

theorem nested (s : Word) : ChainShape (build s) :=
  fold_chain ⟨none, 0⟩ trivial s

theorem winner (s : Word) (v : Weight) (x : Nat) :
    won v (tree (build s)) x ↔ wins v s x := by
  simp only [won, eval_build]
  rfl

end LinearMatroid.Chain

namespace LinearMatroid.Chain
open Offline Residual Quota Forest

private theorem mass (v : Weight) (s : Word) (t : Nat) (a : Sync.Contents) :
    let b := (Sync.asOps v s).foldl Sync.step a
    Sync.low t b.live + Sync.low t b.deleted =
      Sync.low t a.live + Sync.low t a.deleted + Sync.low t ((keys s).map v) := by
  induction s generalizing a with
  | nil => simp [Sync.asOps]
  | cons op s ih =>
    cases op with
    | some x =>
      specialize ih (Sync.step a (.ins (v x)))
      simp only [Sync.asOps, List.map_cons, List.foldl_cons, keys_insert,
        Sync.step, Sync.low_cons] at *
      omega
    | none =>
      specialize ih (Sync.step a .pop)
      simp only [Sync.asOps, List.map_cons, List.foldl_cons, keys_pop,
        Sync.step, Sync.low_app] at *
      have := Sync.low_cut a.live 1 t
      omega

/-- Both bags coincide, even for an empty trace or arbitrary unmatched
pops. For distinct occurrence identifiers, use Decision.encode to make
the priorities injective even in the presence of ties. -/
theorem exact_bags (s : Word) (v : Weight) :
    Sync.Same (reference v (tree (build s))) (Sync.run [] (Sync.asOps v s)) := by
  have same (t : Nat) : Sync.low t (reference v (tree (build s))).live =
      Sync.low t (Sync.run [] (Sync.asOps v s)).live := by
    rw [(reference_counts ..).1, eval_build, ← raw_low]
    rfl
  refine ⟨Sync.perm_of_low same, Sync.perm_of_low ?_⟩
  intro t
  have h := (reference_counts v (tree (build s)) t).2
  rw [ids_build, same] at h
  have e := mass v s t ⟨[], []⟩
  simp only [Sync.run, Sync.low_nil, Nat.zero_add] at h e ⊢
  omega

theorem compile_labels {s : Word} {q : Hierarchy} (eq : build s = some q) :
    labels q = keys s := by
  simpa only [eq,tree,ids_compile] using ids_build s

/-- The chain quotas inherit the single-heap bound, including for tied
priorities. No comparison is made to decide the shape or its quotas. -/
theorem linear_optimal {s : Word} {q : Hierarchy} (eq : build s = some q)
    (nd : (keys s).Nodup) :
    ∃ c, Decision.localTo (keys s) c ∧ Decision.depth c ≤ 4096*(keys s).length ∧
      ∀ w, Optimal q w ((keys s).filter (Decision.execute w c)) := by
  have labelsEq := compile_labels eq
  rw [← labelsEq]
  apply Decision.quota_of_solver q (by rwa [labelsEq]) 4096
  unfold Forest.Exact Forest.nkeys
  rw [ids_compile, labelsEq]
  apply (Offline.solve s injective nd (fun _ h => h)).bind (m := 0)
  intro K _ cert
  obtain ⟨a, valid⟩ := cert
  apply Can.leaf
  refine ⟨a, fun v hv x hx => (valid v hv x hx).trans ?_⟩
  simpa only [eq,tree] using (winner s v x).symm

end LinearMatroid.Chain
