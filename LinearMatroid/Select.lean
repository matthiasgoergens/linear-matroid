import LinearMatroid.Decision
import LinearMatroid.Sweep

/-! Instantiate both black boxes of the synchronization reduction with
the same soft-heap-free family of comparison trees. -/
namespace LinearMatroid.Decision
open Offline Residual
open Sync (Bag Contents Same low cut)

private theorem low_decode {xs ys : IDs} (h : ys ⊆ xs) (w : Weight) (t : Nat) :
    low (t * factor xs) (ys.map (encode xs w)) = low t (ys.map w) := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    simp only [List.map_cons, Sync.low_cons, before w (h (by simp : x ∈ x :: ys)),
      ih (fun y hy => h (by simp [hy]))]

private theorem actual {s : Word} (a : Test) (w : Weight)
    (ok : Same (masked (encode (keys s) w) s a)
      (Sync.run [] (Sync.asOps (encode (keys s) w) s))) :
    Same (masked w s a) (Sync.run [] (Sync.asOps w s)) := by
  have live (t : Nat) : low t (masked w s a).live = low t (Sync.run [] (Sync.asOps w s)).live := by
    have h := Sync.low_perm ok.1 (t * factor (keys s))
    rw [← raw_low] at h ⊢
    simp only [masked] at h ⊢
    rw [low_decode List.filter_sublist.subset] at h
    refine h.trans (run_agree ?_ _)
    intro x hx
    simp [below,before w hx]
  refine ⟨Sync.perm_of_low live,Sync.perm_of_low ?_⟩
  intro t
  have h := Sync.low_perm ok.2 (t * factor (keys s))
  have total (v : Weight) (t : Nat) :
      low t (Sync.run [] (Sync.asOps v s)).live + low t (Sync.run [] (Sync.asOps v s)).deleted =
        low t ((keys s).map v) := by
    have aux (r : Word) (c : Contents) :
        low t ((Sync.asOps v r).foldl Sync.step c).live +
        low t ((Sync.asOps v r).foldl Sync.step c).deleted =
        low t c.live + low t c.deleted + low t ((keys r).map v) := by
      induction r generalizing c with
      | nil => simp [Sync.asOps]
      | cons op r ih =>
        cases op with
        | some x =>
          specialize ih (Sync.step c (.ins (v x)))
          simp only [Sync.asOps,List.map_cons,List.foldl_cons,keys_insert,Sync.step,Sync.low_cons] at *
          omega
        | none =>
          specialize ih (Sync.step c .pop)
          simp only [Sync.asOps,List.map_cons,List.foldl_cons,keys_pop,Sync.step,Sync.low_app] at *
          have := Sync.low_cut c.live 1 t
          omega
    simpa [Sync.run] using aux s ⟨[],[]⟩
  have ht := total (encode (keys s) w) (t * factor (keys s))
  rw [←h,←Sync.low_perm ok.1] at ht
  simp only [masked] at ht
  rw [low_decode List.filter_sublist.subset,low_decode List.filter_sublist.subset,
    low_decode (fun _ hx => hx)] at ht
  specialize live t
  have := total w t
  simp only [masked] at live ⊢
  omega

/-- Number insertions from zero. The tree shape depends on the operation
types alone. -/
def shape : List Sync.Mod → Word
  | [] => []
  | .pop :: r => none :: shape r
  | .ins _ :: r => some r.length :: shape r

def weights : List Sync.Mod → Weight
  | [] => fun _ => 0
  | .pop :: r => weights r
  | .ins x :: r => fun i => if i = r.length then x else weights r i

theorem numbered (ops : List Sync.Mod) :
    (keys (shape ops)).Nodup ∧
    (∀ x ∈ keys (shape ops), x < ops.length) ∧ Sync.asOps (weights ops) (shape ops) = ops := by
  induction ops with
  | nil => simp [shape,Sync.asOps]
  | cons op r ih =>
    obtain ⟨nd,bound,h⟩ := ih
    cases op with
    | pop =>
      simp only [shape,keys_pop,List.length_cons,weights,Sync.asOps,List.map_cons] at *
      exact ⟨nd,fun x hx => by have := bound x hx; omega,by rw [h]⟩
    | ins x =>
      have e : Sync.asOps (weights (.ins x :: r)) (shape r) = Sync.asOps (weights r) (shape r) := by
        unfold Sync.asOps
        apply List.map_congr_left
        intro op ho
        cases op with
        | none => rfl
        | some y =>
          have hy : y ∈ keys (shape r) := List.mem_filterMap.mpr ⟨some y,ho,rfl⟩
          simp [weights, Nat.ne_of_lt (bound y hy)]
      rw [shape,keys_insert,List.nodup_cons]
      refine ⟨⟨fun hy => (Nat.lt_irrefl _) (bound _ hy),nd⟩,?_,?_⟩
      · intro y hy
        rw [List.length_cons]
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · have := bound y hy; omega
      · change Sync.Mod.ins (weights _ r.length) :: Sync.asOps _ (shape r) = _
        rw [e,h]; simp [weights]

noncomputable def tree (s : Word) (nd : (keys s).Nodup) := Classical.choose (offline s nd)

noncomputable def evaluate (ops : List Sync.Mod) : Contents :=
  masked (weights ops) (shape ops) (execute (weights ops) (tree (shape ops) (numbered ops).1))

theorem evaluate_correct (ops : List Sync.Mod) : Same (evaluate ops) (Sync.run [] ops) := by
  have h := (Classical.choose_spec (offline _ (numbered ops).1)).2.2 (weights ops)
  have a := actual _ _ h
  change Same (evaluate ops) _ at a; rw [(numbered ops).2.2] at a; exact a

def selectionOps (xs : Bag) (b : Nat) := xs.map Sync.Mod.ins ++ List.replicate b Sync.Mod.pop

noncomputable def select (xs : Bag) (b : Nat) := (evaluate (selectionOps xs b)).deleted

theorem select_correct : Sync.Sweep.Correct select := by
  intro xs k _
  apply (evaluate_correct _).2.trans
  apply Sync.perm_of_low
  intro t
  have pop (c : Contents) (i : Nat) :
      low t ((List.replicate i Sync.Mod.pop).foldl Sync.step c).deleted =
      min i (low t c.live) + low t c.deleted := by
    induction i generalizing c with
    | zero => simp
    | succ i ih =>
      rw [List.replicate_succ,List.foldl_cons,ih]
      simp only [Sync.step,Sync.low_app]
      have := Sync.low_cut c.live 1 t
      omega
  have push (ys : Bag) (c : Contents) :
      low t ((ys.map Sync.Mod.ins).foldl Sync.step c).live = low t ys + low t c.live ∧
      ((ys.map Sync.Mod.ins).foldl Sync.step c).deleted = c.deleted := by
    induction ys generalizing c with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons,List.foldl_cons]
      specialize ih (Sync.step c (.ins y))
      simp only [Sync.step,Sync.low_cons] at ih ⊢
      exact ⟨by omega,ih.2⟩
  rw [Sync.run,selectionOps,List.foldl_append,pop,(push xs _).1,(push xs _).2,
      (Sync.low_cut xs k t).2]
  simp

theorem select_depth (xs : Bag) (b : Nat) :
    depth (tree _ (numbered (selectionOps xs b)).1) ≤ 4096*xs.length := by
  have len (ys : Bag) : (keys (shape (selectionOps ys b))).length = ys.length := by
    induction ys with
    | nil => induction b <;> simp_all [selectionOps,List.replicate_succ,shape]
    | cons y ys ih => simp [selectionOps,shape] at *; exact ih
  rw [← len xs] -- the input of the bound remains xs
  exact (Classical.choose_spec (offline _ (numbered (selectionOps xs b)).1)).2.1

theorem sweep_selection {rs : List Sync.Sweep.Layer} (h : Sync.Sweep.Heap rs)
    {b : Nat} (hb : 0 < b) :
    Same ⟨Sync.Sweep.remainder select b rs,Sync.Sweep.sweep select b rs⟩
      (cut (Sync.Sweep.nodes rs) b) ∧
    4096 * Sync.Sweep.volume select b rs ≤ 16384 * Sync.charge (Sync.Sweep.nodes rs).length b := by
  have := Sync.Sweep.volume_charge select_correct hb h
  exact ⟨Sync.Sweep.batch_correct select_correct b h,by omega⟩

end LinearMatroid.Decision
