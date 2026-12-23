import LinearMatroid.Repack
import LinearMatroid.PacketVolume
import LinearMatroid.Decision

namespace LinearMatroid.LaminarPackets
open Offline
open Forest (Tree ids eval won nkeys Safe Exact vacant reduction sameRank pay)

def Planned (l : Bool) (s : Tree) (K : Worlds) :=
  ¬(∃ v, K v) ∨ ∃ p : PacketTree, 2048*cost p ≤ nkeys s ∧
    (ids (orig p)).Perm (ids s) ∧
    ∀ v, K v → valid l v p ∧ ∀ t, eval (cheap v t) (orig p) = eval (cheap v t) s

theorem prepareTree (l : Bool) (s : Tree) (K : Worlds) (nd : (ids s).Nodup)
    (safe : Safe K) (big : 32768 < nkeys s) :
    Can K (Planned l s) (131100*nkeys s) := by
  rw [show 131100*nkeys s = 131072*nkeys s + 28*nkeys s by omega]
  apply (Forest.batchLarge l s K nd safe big).bind
  intro J _ hj
  rcases hj with e|⟨p,hp,perm,g⟩
  · exact .leaf (.inl e)
  have len : (ids (Forest.orig p)).length = nkeys s := perm.length_eq
  rw [← len]
  apply (repack l p J).bind (m := 0)
  intro L sl hl
  obtain ⟨u,eu,cu,gu⟩ := hl
  exact .leaf (.inr ⟨u,by omega,eu.symm ▸ perm,
    fun v hv => ⟨gu v hv,by rw [eu]; exact (g v (sl v hv)).2⟩⟩)

set_option maxHeartbeats 800000 in
theorem solvePackets (s : Tree) (K : Worlds) (nd : (ids s).Nodup) (safe : Safe K) :
    Can K (Exact s) (12585600*nkeys s) := by
  classical
  induction s using WellFounded.induction (measure nkeys).wf generalizing K with
  | h s ih =>
    by_cases short : nkeys s ≤ 32768
    · refine ((Forest.queryAt K (ids s) short).bind
        (m := 0) (target := Exact s) ?_).mono (by unfold nkeys; omega)
      intro J _ known
      by_cases ex : ∃ w, J w
      · obtain ⟨w,hw⟩ := ex
        exact .leaf ⟨fun x => decide (won w s x), fun v hv x hx =>
          decide_eq_true_iff.trans (Forest.won_agree (known w v hw hv) hx)⟩
      · exact vacant ex
    let l := decide (2*eval (fun _ => true) s ≤ nkeys s)
    have init := prepareTree l s K nd safe (by omega)
    refine (init.bind (m := 12454500*nkeys s) (target := Exact s) ?_).mono (by omega)
    intro J sub closed
    by_cases ex : ∃ w, J w
    · obtain ⟨w,hw⟩ := ex
      obtain ⟨p,bound,perm,agree⟩ := closed.resolve_left (by exact fun h => h ⟨w,hw⟩)
      obtain ⟨good,eq⟩ := agree w hw
      have len : (ids (orig p)).length = nkeys s := perm.length_eq
      have few : 2048*cost p ≤ (ids (orig p)).length := by omega
      have orient : if l then 2*eval (fun _ => true) (orig p) ≤ (ids (orig p)).length
                    else (ids (orig p)).length ≤ 2*eval (fun _ => true) (orig p) := by
        rw [len,sameRank w s _ perm eq]
        simp only [l,decide_eq_true_eq]
        split <;> omega
      have ndo := perm.nodup_iff.mpr nd
      obtain ⟨nds,small,_,_⟩ := packet_info good ndo (fun _ => false)
      change 12*nkeys (samp l p) ≤ _ at small
      have recS := ih (samp l p) (by change nkeys _ < nkeys s; omega) J nds
        (fun u hu => safe u (sub u hu))
      refine (recS.bind (m := 12454500*nkeys s - 12585600*nkeys (samp l p))
        (target := Exact s) ?_).mono (by omega)
      intro L sl ha
      obtain ⟨a,ans⟩ := ha
      by_cases exL : ∃ v, L v
      · obtain ⟨v,hv⟩ := exL
        have ok : Safe L := fun u hu => safe u (sub u (sl u hu))
        have ar := Forest.rank_count nds (ok v hv) (ans v hv)
        have prog := packet_progress good few orient ar
        change (ids (orig p)).length + 96*nkeys (samp l p) ≤ _ at prog
        obtain ⟨_,_,dm,sm⟩ := packet_info good ndo a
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

/-- Independent derivation using the two-sided packets at every large
recursive call, including the low-rank auxiliary samples. -/
theorem tree_bound (s : Tree) (nd : (ids s).Nodup) :
    ∃ c, Decision.localTo (ids s) c ∧ Decision.depth c ≤ 12585600*(ids s).length ∧
      ∀ w, let v := Decision.encode (ids s) w
           Sync.Same (Forest.result v s (Decision.execute w c)) (Forest.reference v s) := by
  have sol := solvePackets s injective nd (fun _ h => h)
  obtain ⟨c,h,d,r⟩ := Decision.realize (xs:=ids s) (R:=fun v a =>
    ∀ x ∈ ids s, a x = true ↔ won v s x) sol
  exact ⟨c,h,d,fun w => Forest.result_correct nd (Decision.strict _ _) (r w (Decision.strict _ _))⟩

end LinearMatroid.LaminarPackets

namespace LinearMatroid.Decision
open Quota Offline

theorem packet_laminar (s : Hierarchy) (nd : (labels s).Nodup) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ 12585600*(labels s).length ∧
      ∀ w, Optimal s w ((labels s).filter (execute w c)) := by
  exact quota_of_solver s nd _
    (LaminarPackets.solvePackets (compile s) injective (by simpa) (fun _ h => h))

end LinearMatroid.Decision
