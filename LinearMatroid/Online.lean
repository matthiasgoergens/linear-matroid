import LinearMatroid.Select

namespace LinearMatroid.Decision
open Sync Sync.Sweep

/-- A batch state supplies the rank layout of the old heap after adding
the local losers. Keeping the representation current is a separate
binomial-forest maintenance obligation. -/
def Layout (xs : Bag) (rs : List Layer) := Heap rs ∧ (nodes rs).Perm xs

noncomputable def remove (rs : List Layer) (b : Nat) : Contents :=
  if b = 0 then ⟨nodes rs,[]⟩ else ⟨remainder select b rs, sweep select b rs⟩

theorem remove_correct {xs : Bag} {rs : List Layer} (lay : Layout xs rs) (b : Nat) :
    Same (remove rs b) (cut xs b) := by
  by_cases h : b = 0
  · subst b
    simp only [remove,ite_true,cut,List.drop_zero,List.take_zero]
    exact ⟨lay.2.trans (List.mergeSort_perm _ _).symm, .refl _⟩
  rw [remove,ite_eq_right h]
  have p := batch_correct select_correct b lay.1
  constructor
  · apply p.1.trans
    apply perm_of_low
    intro t
    rw [(low_cut _ _ t).1,(low_cut xs b t).1,low_perm lay.2]
  · apply p.2.trans
    apply perm_of_low
    intro t
    rw [(low_cut _ _ t).2,(low_cut xs b t).2,low_perm lay.2]

/-- The layout may depend on the current set of keys. The quantifier is
local to this observation. No oracle for layouts on all possible bags is
required. -/
theorem epoch (q : Bag) (ops : List Sync.Mod) {rs : List Layer}
    (lay : Layout (q ++ (evaluate ops).deleted) rs) :
    let b := delta q.length ops
    Same ⟨(remove rs b).live ++ (evaluate ops).live,(remove rs b).deleted⟩ (run q ops) := by
  have a := sync_correct (batch:=cut) evaluate_correct (fun _ _ _ => same_refl _) q ops
  have p := remove_correct lay (delta q.length ops)
  exact ⟨(p.1.append_right _).trans a.1,p.2.trans a.2⟩

/-- Sum of decision tree depths for the actual candidate lists of a sweep.
A zero batch bypasses the sweep. -/
noncomputable def depths (b : Nat) : List Layer → Nat
  | [] => 0
  | r :: rs =>
    let c := extend r (sweep select b rs)
    depth (tree _ (numbered (selectionOps c (min b c.length))).1) + depths b rs

theorem depths_le (b : Nat) (rs : List Layer) : depths b rs ≤ 4096 * volume select b rs := by
  induction rs with
  | nil => simp [depths,volume]
  | cons r rs ih =>
    rw [depths,volume,Nat.mul_add]
    exact Nat.add_le_add (select_depth _ _) ih

noncomputable def calls (b : Nat) (rs : List Layer) := if b = 0 then 0 else depths b rs

theorem calls_le {rs : List Layer} {n : Nat} (h : Heap rs)
    (size : (nodes rs).length ≤ n) (b : Nat) : calls b rs ≤ 16384 * charge n b := by
  unfold calls
  split
  · omega
  · have := sweep_selection h (b:=b) (by omega)
    have := charge_mono size b
    have := depths_le b rs
    omega

def deletions (bs : List (Nat × List Layer)) := bs.map Prod.fst

theorem all_calls (n : Nat) (bs : List (Nat × List Layer))
    (ok : ∀ p ∈ bs, Heap p.2 ∧ (nodes p.2).length ≤ n) :
    (bs.map (fun p => calls p.1 p.2)).sum ≤
      16384 * ((deletions bs).sum * (2 + bs.length.log2) + n) := by
  have le : (bs.map (fun p => calls p.1 p.2)).sum ≤
      16384 * ((deletions bs).map (charge n)).sum := by
    induction bs with
    | nil => simp
    | cons p bs ih =>
      rw [List.forall_mem_cons] at ok
      simp only [deletions,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (calls_le ok.1.1 ok.1.2 _) (ih ok.2)
  apply Nat.le_trans le
  apply Nat.mul_le_mul_left
  simpa only [deletions,List.length_map] using batch_total n (deletions bs)

end LinearMatroid.Decision
