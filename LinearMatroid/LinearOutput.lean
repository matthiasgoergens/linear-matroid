import LinearMatroid.TwoExecute

/-! Decode a certified mask, independently of its storage and the
algorithm that computed it. The masks can be queried in any order. -/
namespace LinearMatroid.Two.Direct
open Offline TwoHeap

theorem accepted_correct {s : Tree} {w : Weight} {a : Test}
    (nd : (ids s).Nodup) (cl : size s = 0) (inj : injective w)
    (h : ∀ x ∈ ids s, a x = true ↔ hit w s x) :
    ((ids s).filter (fun x => !a x)).Perm (reference w s).accepted := by
  have p := partition w s
  have dis := p.nodup_iff.mpr nd
  have empty : (reference w s).live = [] := by
    have e := congrArg TwoEndpoints.Counts.size (evaluation w 0 s)
    rw [size_eq,cl] at e
    exact List.eq_nil_of_length_eq_zero e.symm
  simp only [BagIds,empty,List.append_nil,List.nodup_append] at dis
  apply (List.perm_ext_iff_of_nodup (nd.filter _) dis.1).mpr
  intro x
  have acc : x ∈ (reference w s).accepted → x ∈ ids s := fun hx =>
    p.subset (by simp [BagIds,hx])
  by_cases hx : x ∈ ids s
  · have hitR : a x = true ↔ x ∈ (reference w s).rejected := by
      rw [h x hx,hit,TwoHeap.evaluation,TwoHeap.evaluation]
      exact TwoCompile.member inj x _
    have mem := p.symm.subset hx
    simp only [BagIds,empty,List.append_nil,List.mem_append] at mem
    simp only [List.mem_filter,hx,true_and,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hitR]
    exact ⟨fun hn => mem.resolve_right hn,fun ha hr => dis.2.2 x ha x hr rfl⟩
  · exact ⟨fun h => (hx (List.mem_filter.mp h).1).elim,fun h => (hx (acc h)).elim⟩

/-- The minimum completion gives a, the maximum completion gives b. -/
theorem classify_from_masks {s : Tree} {w : Weight} {a b : Test}
    (nd : (ids s).Nodup) (inj : injective w)
    (ha : ∀ x ∈ ids s, a x = true ↔ hit w (finish true s) x)
    (hb : ∀ x ∈ ids s, b x = true ↔ hit w (finish false s) x) :
    ∀ x ∈ ids s, (x ∈ (ids s).filter b ↔ x ∈ (reference w s).rejected) ∧
      (x ∈ (ids s).filter (fun i => a i && !b i) ↔ x ∈ (reference w s).live) ∧
      (x ∈ (ids s).filter (fun i => !a i) ↔ x ∈ (reference w s).accepted) := by
  intro x hx
  obtain ⟨rj,ac,lv⟩ := recover nd inj ha hb x hx
  simp only [List.mem_filter,hx,true_and,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨rj,lv,ac⟩

/-- A quota solver may return the accepted labels in a different order
from the original tree. The proof also covers taking k at the upper endpoint. -/
theorem upper_label_output {s : TwoExchange.Tree} {k : Nat} {w : Weight} {a : Test}
    {out : IDs} (nd : (TwoExchange.labels s).Nodup)
    (feas : ∃ b, TwoExchange.Basis s k b)
    (h : ∀ x ∈ ids (TwoCompile.fixed s k), a x = true ↔
      hit (Decision.encode (TwoExchange.labels s) w) (TwoCompile.fixed s k) x)
    (labels : out.Perm ((ids (TwoCompile.fixed s k)).filter (fun x => !a x))) :
    TwoCompile.Optimal s k w out := by
  rw [TwoCompile.ids_fixed] at h labels
  obtain ⟨ok,best⟩ := TwoCompile.optimal nd feas h
  refine ⟨⟨TwoExchange.fits_perm ok.1 labels,labels.length_eq.trans ok.2⟩,?_⟩
  intro b hb
  have dom (t : Nat) : Quota.above t (b.map w) ≤ Quota.above t (out.map w) := by
    rw [Quota.above_perm (labels.map w) t]
    exact (best b hb).2 t
  exact ⟨Quota.score_le dom,dom⟩

end LinearMatroid.Two.Direct
