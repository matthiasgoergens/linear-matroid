import LinearMatroid.PlanTree

namespace LinearMatroid.Forest
open Offline Residual

/-- A completed tree, a stream to run on its output, and labels
excluded inside side subtrees. Never feed those labels to the stream. -/
structure Buffer where
  p : PlanTree
  d : IDs
  u : Word

def Buffer.pending (b : Buffer) := b.d ++ keys b.u
def Buffer.labels (b : Buffer) := ids (orig b.p) ++ b.pending
def Buffer.value (b : Buffer) (f : Test) := run f b.u (eval f (orig b.p))

structure Covers (l : Bool) (s : Tree) (K : Worlds) (b : Buffer) : Prop where
  perm : b.labels.Perm (ids s)
  ok : ∀ v, K v → valid l v b.p ∧ ∀ t, b.value (cheap v t) = eval (cheap v t) s

theorem Covers.weaken {l s K b} (c : Covers l s K b) {J : Worlds}
    (h : ∀ w, J w → K w) : Covers l s J b :=
  ⟨c.perm,fun w hw => c.ok w (h w hw)⟩

def Closed (l : Bool) (s : Tree) (h : Nat) (K : Worlds) :=
  ¬(∃ w, K w) ∨ ∃ p, cost p ≤ h ∧ (ids (orig p)).Perm (ids s) ∧
    ∀ v, K v → valid l v p ∧ ∀ t, eval (cheap v t) (orig p) = eval (cheap v t) s

theorem queryAt {cap : Nat} (K : Worlds) (xs : IDs) (le : xs.length ≤ cap) :
    Can K (fun J => ∀ w v, J w → J v → agrees w v xs) (cap*xs.length) := by
  have a := allPairs K (xs.map some)
  have he : keys (xs.map some) = xs := by clear a le; induction xs <;> simp_all
  rw [he,Nat.pow_two] at a
  exact a.mono (Nat.mul_le_mul_right _ le)

private theorem ids_step (p : PlanTree) (b : Batch) :
    (ids (orig (.step p b))).Perm (ids (orig p) ++ b.g.xs) := by
  simpa only [orig,keys_batch] using ids_extend (orig p) (batch b.g.xs b.k)

theorem flushAt {cap : Nat} {K : Worlds} {l : Bool} {b : Buffer} {s : Tree}
    (c : Covers l s K b) (le : b.pending.length ≤ cap) (h : Nat) (hc : cost b.p+3 ≤ h) :
    Can K (Closed l s h) (cap*b.pending.length) := by
  apply (queryAt K b.pending le).bind (m := 0)
  intro J sub known
  apply Can.leaf
  by_cases ex : ∃ w, J w
  · obtain ⟨w,hw⟩ := ex
    obtain ⟨D,F,k,hp,hr⟩ := Sync.block b.u w
    change (D++F).Perm (keys b.u) at hp
    obtain ⟨gd,pd,dd⟩ := group l w D
    obtain ⟨gf,pf,ff⟩ := group l w F
    obtain ⟨gr,pr,rr⟩ := group l w b.d
    let r : PlanTree := .step .nil ⟨gr,b.d.length⟩
    let z : PlanTree := .join b.p r
    let y : PlanTree := .step z ⟨gd,k⟩
    refine .inr ⟨.step y ⟨gf,0⟩,by simp [cost,y,z,r]; omega,?_,?_⟩
    · have hrp : (ids (orig r)).Perm b.d := by
        apply (ids_step .nil ⟨gr,b.d.length⟩).trans
        simpa [orig,ids] using pr
      have hz : (ids (orig z)).Perm (ids (orig b.p) ++ b.d) :=
        hrp.append_left _
      apply (ids_step y ⟨gf,0⟩).trans
      apply (((ids_step z ⟨gd,k⟩).trans (hz.append pd)).append pf).trans
      apply List.Perm.trans _ c.perm
      simp only [Buffer.labels, Buffer.pending,List.append_assoc]
      exact (hp.append_left _).append_left _
    intro v hv
    have a := known w v hw hv
    have ad : agrees w v b.d := fun i hi j hj =>
      a i (List.mem_append_left _ hi) j (List.mem_append_left _ hj)
    have au : agrees w v (keys b.u) := fun i hi j hj =>
      a i (List.mem_append_right _ hi) j (List.mem_append_right _ hj)
    have du : agrees w v D := fun i hi j hj =>
      au i (hp.subset (List.mem_append_left _ hi)) j (hp.subset (List.mem_append_left _ hj))
    have fu : agrees w v F := fun i hi j hj =>
      au i (hp.subset (List.mem_append_right _ hi)) j (hp.subset (List.mem_append_right _ hj))
    obtain ⟨old,vo⟩ := c.ok v (sub v hv)
    refine ⟨⟨⟨⟨old,⟨trivial,rr v ad⟩⟩,dd v du⟩,ff v fu⟩,?_⟩
    intro t
    have zero : eval (cheap v t) (orig r) = 0 := by
      simp only [r,orig,eval_extend,run_batch,eval,pr.countP_eq]
      have := List.countP_le_length (l := b.d) (p := cheap v t)
      omega
    rw [← vo t]
    simp only [y,z,orig,eval_extend,run_batch,eval,pd.countP_eq,pf.countP_eq,
      Nat.sub_zero,Buffer.value]
    have re := hr v au t (eval (cheap v t) (orig b.p))
    change Sync.raw (cheap v t) b.u _ = _ at re
    rw [raw_eq _ b.u]
    rw [zero,Nat.add_zero,re]
    rfl
  · exact .inl ex

theorem queryIDs (K : Worlds) (xs : IDs) (le : xs.length ≤ 2048) :
    Can K (fun J => ∀ w v, J w → J v → agrees w v xs) (2048*xs.length) :=
  queryAt K xs le

theorem flush {K : Worlds} {l : Bool} {b : Buffer} {s : Tree}
    (c : Covers l s K b) (le : b.pending.length ≤ 2048) (h : Nat) (hc : cost b.p+3 ≤ h) :
    Can K (Closed l s h) (2048*b.pending.length) :=
  flushAt c le h hc

end LinearMatroid.Forest
