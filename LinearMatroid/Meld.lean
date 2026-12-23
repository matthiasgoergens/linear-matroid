import LinearMatroid.BatchTree
import LinearMatroid.Branch
import LinearMatroid.ForestReduce

namespace LinearMatroid.Forest
open Offline Residual

def Exact (s : Tree) (K : Worlds) := ∃ a : Test,
  ∀ v, K v → ∀ x ∈ ids s, a x = true ↔ won v s x

theorem vacant {K : Worlds} {s : Tree} {n : Nat} (h : ¬∃ v, K v) :
    Can K (Exact s) n :=
  .leaf ⟨fun _ => false,fun v hv => (h ⟨v,hv⟩).elim⟩

theorem sameRank (v : Weight) (s r : Tree) (p : (ids r).Perm (ids s))
    (eq : ∀ t, eval (cheap v t) r = eval (cheap v t) s) :
    eval (fun _ => true) r = eval (fun _ => true) s := by
  have bound (xs : IDs) : ∃ t, ∀ x ∈ xs, v x < t := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons x xs ih =>
      obtain ⟨t,h⟩ := ih
      exact ⟨t+v x+1, by intro y hy; rcases List.mem_cons.mp hy with rfl|hy
                         · omega
                         · have := h y hy; omega⟩
  obtain ⟨t,ht⟩ := bound (ids s)
  have hs : ∀ x ∈ ids s, cheap v t x = true := fun x hx => decide_eq_true (ht x hx)
  exact (eval_on_ids (s:=r) (f:=cheap v t) (g:=fun _ => true)
    (fun x hx => hs x (p.subset hx))).symm.trans
      ((eq t).trans (eval_on_ids (g:=fun _ => true) hs))

theorem pay (xs ys : IDs) (d : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length + (ys.filter (fun x => !(decide (x ∈ xs)))).length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp; exact List.length_filter_le _ _
  | cons x xs ih =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (sub (by simp : x ∈ x::xs))
    obtain ⟨nx,dx⟩ := List.nodup_cons.mp d
    have s : xs ⊆ u++v := by
      intro y hy
      have := sub (by simp [hy] : y ∈ x :: xs)
      simp at this ⊢
      rcases this with h | rfl | h
      · exact .inl h
      · contradiction
      · exact .inr h
    specialize ih (u++v) dx s
    have aux (z : IDs) :
        (z.filter fun y => !(decide (y ∈ x::xs))).length ≤
        (z.filter fun y => !(decide (y ∈ xs))).length := by
      induction z with
      | nil => simp
      | cons a z hz =>
        by_cases h : a = x <;> by_cases k : a ∈ xs <;> simp [h,k,nx] at hz ⊢ <;> omega
    have := aux u
    have := aux v
    simp only [List.length_cons,List.filter_append,List.length_append,List.filter_cons] at ih ⊢
    split
    · rename_i hh; simp at hh
    omega

set_option maxHeartbeats 800000 in
theorem solveTree (s : Tree) (K : Worlds) (nd : (ids s).Nodup) (safe : Safe K) :
    Can K (Exact s) (65536*nkeys s) := by
  classical
  induction s using WellFounded.induction (measure nkeys).wf generalizing K with
  | h s ih =>
    by_cases short : nkeys s ≤ 1024
    · refine ((queryIDs K (ids s) (show nkeys s ≤ 2048 by omega)).bind
        (m := 0) (target := Exact s) ?_).mono (by unfold nkeys; omega)
      intro J _ known
      by_cases ex : ∃ w, J w
      · obtain ⟨w,hw⟩ := ex
        exact .leaf ⟨fun x => decide (won w s x), fun v hv x hx =>
          decide_eq_true_iff.trans (won_agree (known w v hw hv) hx)⟩
      · exact vacant ex
    let l := decide (2*eval (fun _ => true) s ≤ nkeys s)
    have init := batchTree l s K nd safe (by omega)
    refine (init.bind (m := 61440*nkeys s) (target := Exact s) ?_).mono (by omega)
    intro J sub closed
    by_cases ex : ∃ w, J w
    · obtain ⟨w,hw⟩ := ex
      obtain ⟨p,bound,perm,agree⟩ := closed.resolve_left (by exact fun h => h ⟨w,hw⟩)
      obtain ⟨good,eq⟩ := agree w hw
      have len : (ids (orig p)).length = nkeys s := perm.length_eq
      have few : 96*cost p ≤ (ids (orig p)).length := by omega
      have orient : if l then 2*eval (fun _ => true) (orig p) ≤ (ids (orig p)).length
                    else (ids (orig p)).length ≤ 2*eval (fun _ => true) (orig p) := by
        rw [len,sameRank w s _ perm eq]
        simp only [l,decide_eq_true_eq]
        split <;> omega
      have ndo := perm.nodup_iff.mpr nd
      obtain ⟨nds,small,_,_⟩ := info good ndo (fun _ => false)
      change 4*nkeys (samp l p) ≤ _ at small
      have recS := ih (samp l p) (by change nkeys _ < nkeys s; omega) J nds
        (fun u hu => safe u (sub u hu))
      refine (recS.bind (m := 61440*nkeys s - 65536*nkeys (samp l p))
        (target := Exact s) ?_).mono (by omega)
      intro L sl ha
      obtain ⟨a,ans⟩ := ha
      by_cases exL : ∃ v, L v
      · obtain ⟨v,hv⟩ := exL
        have ok : Safe L := fun u hu => safe u (sub u (sl u hu))
        have ar := rank_count nds (ok v hv) (ans v hv)
        have prog := progress good few orient ar
        change 16*nkeys (samp l p) + _ ≤ _ at prog
        obtain ⟨_,_,dm,sm⟩ := info good ndo a
        let m : Test := fun x => decide (x ∈ marks a p)
        obtain ⟨r,pr,res⟩ := reduction s l m nd
        have payR : (marks a p).length + nkeys r ≤ nkeys s := by
          unfold nkeys
          rw [pr.length_eq]
          exact pay _ _ dm (fun _ h => perm.subset (sm h))
        have cert : ∀ u, L u → ∀ x ∈ ids s, m x = true → (won u s x ↔ l = false) := by
          intro u hu x _ hx
          obtain ⟨gu,eu⟩ := agree u (sl u hu)
          have cc := certify gu ndo (ok u hu) (ans u hu) x (of_decide_eq_true hx)
          simpa only [won,eu] using cc
        have ndr := pr.nodup_iff.mpr (nd.filter _)
        have recR := ih r (by change nkeys _ < nkeys s; omega) L ndr ok
        refine (recR.bind (m := 0) (target := Exact s) ?_).mono (by omega)
        intro H sh hr
        obtain ⟨b,ansR⟩ := hr
        refine .leaf ⟨fun x => if m x then !l else b x,?_⟩
        intro u hu x hx
        cases h : m x
        · have mem : x ∈ ids r := pr.symm.subset (by simp [hx,h])
          simpa [h] using (ansR u hu x mem).trans
            (res u (ok u (sh u hu)) (cert u (sh u hu)) x h)
        · simpa [h] using (cert u (sh u hu) x hx h).symm
      · exact vacant exL
    · exact vacant ex

theorem meld_evaluation (s : Tree) (nd : (ids s).Nodup) :
    Can injective (fun K => ∃ a : Test, ∀ v, K v →
      Sync.Same (result v s a) (reference v s)) (65536*(ids s).length) := by
  apply (solveTree s injective nd (fun _ h => h)).bind (m := 0)
  intro K sub ha
  obtain ⟨a,ans⟩ := ha
  exact .leaf ⟨a,fun v hv => result_correct nd (sub v hv) (ans v hv)⟩

end LinearMatroid.Forest
