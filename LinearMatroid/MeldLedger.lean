import LinearMatroid.MeldTrace
import LinearMatroid.TwoMass

namespace LinearMatroid.MeldTrace
open Sync MeldSync
noncomputable section

def length : Program → Nat
  | .empty => 0
  | .edit p _ | .ask p _ => length p + 1
  | .meld p q => length p + length q + 1

def requests : Program → Nat
  | .empty => 0
  | .edit p op => requests p + pops [op]
  | .ask p _ => requests p
  | .meld p q => requests p + requests q

def active : Buffer → Nat
  | .newTree _ => 0
  | .path _ _ => 1

def pending : Buffer → Nat
  | .newTree _ => 0
  | .path _ ops => pops ops

def batch : Buffer → List Nat
  | .newTree _ => []
  | .path s ops => [delta s.live.length ops]

def fork : Buffer → Buffer → List Nat
  | .path s a, .path t b => batch (.path s a) ++ batch (.path t b)
  | _, _ => []

def batches : Program → List Nat
  | .empty => []
  | .edit p _ => batches p
  | .ask p _ => batches p ++ batch (build p)
  | .meld p q => batches p ++ batches q ++ fork (build p) (build q)

theorem delta_le (ops : Ops) (n : Nat) : delta n ops ≤ pops ops := by
  suffices ∀ c : Nat × Nat, (ops.foldl sizes c).2 ≤ c.2 + pops ops by
    simpa [delta] using this (n,0)
  induction ops with
  | nil => simp
  | cons op ops ih =>
    intro c
    specialize ih (sizes c op)
    cases op <;> simp [sizes,pops] at * <;> omega

@[simp] theorem pops_append (a b : Ops) : pops (a++b) = pops a + pops b := by
  simp [pops]

@[simp] theorem pops_ins (xs : Bag) : pops (xs.map Sync.Mod.ins) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pops]

theorem fork_bound (a b : Buffer) :
    (fork a b).length + 2 * active (combine a b) ≤ 2 * active a + 2 * active b ∧
    (fork a b).sum + pending (combine a b) ≤ pending a + pending b := by
  cases a <;> cases b <;> simp [fork,batch,active,pending,combine,attach]
  rw [show pops [] = 0 by rfl, Nat.add_zero]
  exact Nat.add_le_add (delta_le ..) (delta_le ..)

theorem bounds (p : Program) :
    (batches p).length + 2 * active (build p) ≤ 2 * (reports p).length ∧
    (batches p).sum + pending (build p) ≤ requests p := by
  induction p with
  | empty => exact ⟨.refl,.refl⟩
  | edit p op ih =>
    rw [batches,build,reports,requests]
    cases e : build p <;> rw [e] at ih <;>
      simp only [active,add,pending,pops_append] at * <;> omega
  | meld p q a b =>
    have := fork_bound (build p) (build q)
    simp only [batches,build,reports,requests,List.sum_append,List.length_append]
    omega
  | ask p q ih =>
    simp only [batches,build,reports,requests,List.sum_append,List.length_append]
    cases e : build p with
    | newTree t =>
      rw [e] at ih
      simp [active,pending,batch,pops] at *; omega
    | path s ops =>
      rw [e] at ih
      have h := delta_le ops s.live.length
      simp [active,pending,batch] at *
      simp [pops] at *; omega

theorem amortised (p : Program) :
    ((batches p).map (MeldCosts.sweep (length p))).sum ≤
      4 * length p + 3 * requests p * (1 + Nat.log2 ((reports p).length+1)) := by
  have := bounds p
  apply MeldCosts.total_bound <;> omega

/-- A fresh tree reserves its evaluation plus one transfer of its survivors.
The incoming old queue is never part of a path's local input size. -/
def reserve : Buffer → Nat
  | .newTree t => 2*Two.mass t
  | .path _ ops => ops.length

def localSize : Buffer → Nat
  | .newTree t => Two.mass t
  | .path _ ops => ops.length

def atJoin : Buffer → Buffer → List Buffer
  | .newTree _, .newTree _ => []
  | .newTree a, .path _ _ | .path _ _, .newTree a => [.newTree a]
  | .path a x, .path b y => [.path a x,.path b y]

def tasks : Program → List Buffer
  | .empty => []
  | .edit p _ => tasks p
  | .ask p _ => tasks p ++ [build p]
  | .meld p q => tasks p ++ tasks q ++ atJoin (build p) (build q)

theorem task_batches (p : Program) : (tasks p).flatMap batch = batches p := by
  induction p with
  | empty => rfl
  | edit _ _ ih => exact ih
  | ask p q ih => simp [tasks,batches,ih]
  | meld p q a b =>
    simp only [tasks,batches,List.flatMap_append,a,b]
    cases build p <;> cases build q <;> simp [atJoin,batch,fork]

theorem fresh_le (t : Two.Tree) : (fresh t).live.length ≤ (Two.ids t).length := by
  have h := (TwoHeap.partition id t).length_eq
  simp only [TwoHeap.BagIds,List.length_append] at h
  unfold fresh
  dsimp
  omega

private theorem join_price (a b : Buffer) :
    ((atJoin a b).map localSize).sum + reserve (combine a b) ≤
      reserve a + reserve b + 2 := by
  have e (t : Two.Tree) := Nat.le_trans (fresh_le t) (Two.n_le_mass t)
  cases a <;> cases b <;> simp [atJoin,localSize,reserve,combine,Two.mass,attach]
  all_goals first | omega | (rename_i t _ _; have := e t; omega) |
    (rename_i _ _ t; have := e t; omega)

theorem linear_inputs (p : Program) :
    ((tasks p).map localSize).sum + reserve (build p) ≤ 4*length p + 2 := by
  induction p with
  | empty => decide
  | edit p op ih =>
    rw [tasks,build,length]
    cases e : build p <;> rw [e] at ih <;> cases op <;>
      simp [add,reserve,extend,Two.mass] at * <;> omega
  | ask p q ih =>
    rw [tasks,build,length]
    cases e : build p <;> rw [e] at ih <;>
      simp [reserve,localSize] at * <;> omega
  | meld p q a b =>
    have := join_price (build p) (build q)
    simp only [tasks,build,length,List.map_append,List.sum_append]
    omega

def width : Buffer → Nat
  | .newTree t => (Two.ids t).length
  | .path s ops => s.live.length + ops.length

theorem flush_size (a : Buffer) : (flush a).live.length ≤ width a := by
  rw [(flush_ok a).1.length_eq]
  cases a with
  | newTree t => exact fresh_le t
  | path s ops =>
    change (ops.foldl step s).live.length ≤ s.live.length + ops.length
    induction ops generalizing s with
    | nil => simp
    | cons op ops ih =>
      rw [List.foldl_cons]
      have u := ih (step s op)
      cases op <;> simp [step,cut] at * <;> omega

private theorem width_join (a b : Buffer) : width (combine a b) ≤ width a + width b := by
  have h := flush_size a
  have g := flush_size b
  cases a <;> cases b <;> simp [combine,width,Two.ids,attach,join] at *
  all_goals first | omega | (rename_i t _ _; have := fresh_le t; omega) |
    (rename_i _ _ t; have := fresh_le t; omega)

theorem width_bound (p : Program) : width (build p) ≤ length p := by
  induction p with
  | empty => exact .refl
  | edit p op ih =>
    rw [build,length]
    cases e : build p <;> rw [e] at ih <;> cases op <;>
      simp [add,width,extend,Two.ids] at * <;> omega
  | ask p q ih =>
    have := flush_size (build p)
    cases q <;> simp [build,width,read,length] <;> omega
  | meld p q a b =>
    have := width_join (build p) (build q)
    rw [length,build]
    omega

theorem all_widths (p : Program) : ∀ a ∈ tasks p, width a ≤ length p := by
  induction p with
  | empty => simp [tasks]
  | edit p op ih =>
    intro a ha
    have := ih a ha
    rw [length]; omega
  | ask p q ih =>
    simp only [tasks,List.forall_mem_append,List.forall_mem_singleton,length]
    have := width_bound p
    exact ⟨fun a ha => by have := ih a ha; omega,by omega⟩
  | meld p q ih jh =>
    simp only [tasks,List.forall_mem_append,length]
    refine ⟨⟨fun a ha => by have := ih a ha; omega,fun a ha => by have := jh a ha; omega⟩,?_⟩
    have h := width_bound p
    have g := width_bound q
    generalize build p = l at *
    generalize build q = r at *
    cases l <;> cases r <;> simp [atJoin] <;> omega

end
end LinearMatroid.MeldTrace
