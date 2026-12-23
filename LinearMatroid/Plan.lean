import LinearMatroid.Batches
import LinearMatroid.Mask

namespace LinearMatroid.Offline
open Residual

/-- A fixed plan works simultaneously in all worlds consistent with the
comparisons inside each block. D's pop count includes empty pops, which
may consume items arriving from previous blocks. -/
theorem plan (l : Bool) (w : Weight) (bs : List Word) :
    ∃ ps : List Batch, ps.length = 2*bs.length ∧
      (keys (full ps)).Perm (keys bs.flatten) ∧
      ∀ v, (∀ b ∈ bs, agrees w v (keys b)) →
        (∀ p ∈ ps, Good l v p.g) ∧
        (∀ t q, run (cheap v t) (full ps) q = run (cheap v t) bs.flatten q) := by
  induction bs with
  | nil =>
    refine ⟨[], rfl, .refl _, fun v _ => ⟨?_,fun _ _ => rfl⟩⟩
    simp
  | cons b bs ih =>
    obtain ⟨ps,len,perm,tail⟩ := ih
    obtain ⟨D,F,k,split,eval⟩ := Sync.block b w
    obtain ⟨gd,pd,dd⟩ := group l w D
    obtain ⟨gf,pf,ff⟩ := group l w F
    let d : Batch := ⟨gd,k⟩
    let f : Batch := ⟨gf,0⟩
    have he : full (d :: f :: ps) =
        batch gd.xs k ++ (batch gf.xs 0 ++ full ps) := rfl
    have pp : (gd.xs ++ gf.xs).Perm (keys b) := (pd.append pf).trans split
    refine ⟨d::f::ps, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · rw [he,keys_append,keys_append,keys_batch,keys_batch,List.flatten_cons,
        keys_append,← List.append_assoc]
      exact pp.append perm
    intro v hv
    have ab := hv b (by simp)
    obtain ⟨rest,eq⟩ := tail v (fun a ha => hv a (by simp [ha]))
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · apply dd
        intro x hx y hy
        exact ab x (split.subset (List.mem_append_left _ hx))
          y (split.subset (List.mem_append_left _ hy))
      rcases List.mem_cons.mp hp with rfl | hp
      · apply ff
        intro x hx y hy
        exact ab x (split.subset (List.mem_append_right _ hx))
          y (split.subset (List.mem_append_right _ hy))
      exact rest p hp
    · intro t q
      rw [he,List.flatten_cons,run_append _ _ _ q,run_append _ _ _ q,
        run_append _ _ _ (run _ _ q),eq,run_batch,run_batch,pd.countP_eq,pf.countP_eq,
        Nat.sub_zero,raw_eq _ b q]
      rw [show Sync.raw (cheap v t) b q = (q + D.countP (cheap v t) - k) +
        F.countP (cheap v t) from eval v ab t q]

end LinearMatroid.Offline
