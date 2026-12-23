import LinearMatroid.TwoDirect

/-! Public interfaces to the direct solver. Resolve equal weights in
increasing label order with one oracle call, also when reversing. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison TwoHeap

def tie (le : Oracle) : Oracle := fun x y =>
  if x ≤ y then le x y else !le y x

private theorem tie_spec {xs : IDs} {le : Oracle} {w : Weight} (r : Represents xs le w) :
    Represents xs (tie le) (Decision.encode xs w) := by
  intro x hx y hy
  rw [Decision.ordered w hx hy,tie]
  split
  · rw [r x hx y hy]; omega
  · simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,r y hy x hx]; omega

/-- Like Python Solver.solve, return the accepted labels for a closed tree. -/
def solve (s : Tree) (le : Oracle) : Work IDs :=
  let ans := loop (n s) s (tie le)
  ⟨(ids s).filter (fun x => !ans.val x), ans.calls⟩

theorem solve_correct (s : Tree) (nd : (ids s).Nodup) (cl : size s = 0)
    {le : Oracle} {w : Weight} (r : Represents (ids s) le w) :
    let out := solve s le
    out.calls ≤ 7776*(ids s).length ∧ out.val.Nodup ∧
      out.val.Perm (reference (Decision.encode (ids s) w) s).accepted := by
  let v := Decision.encode (ids s) w
  let a := loop (n s) s (tie le)
  have inj := Decision.strict (ids s) w
  obtain ⟨bound,h⟩ := loop_correct s nd cl (tie_spec r) inj
  have p := partition v s
  have dis := p.nodup_iff.mpr nd
  have empty : (reference v s).live = [] := by
    have e := congrArg TwoEndpoints.Counts.size (evaluation v 0 s)
    rw [size_eq,cl] at e
    exact List.eq_nil_of_length_eq_zero e.symm
  simp only [BagIds,empty,List.append_nil,List.nodup_append] at dis
  refine ⟨bound,nd.filter _,(List.perm_ext_iff_of_nodup (nd.filter _) dis.1).mpr ?_⟩
  intro x
  have acc : x ∈ (reference v s).accepted → x ∈ ids s := fun hx =>
    p.subset (by simp [BagIds,hx])
  by_cases hx : x ∈ ids s
  · have hitR : a.val x = true ↔ x ∈ (reference v s).rejected := by
      rw [show a.val x = true ↔ hit v s x from h x hx,hit,TwoHeap.evaluation,TwoHeap.evaluation]
      exact TwoCompile.member inj x _
    have mem := p.symm.subset hx
    simp only [BagIds,empty,List.append_nil,List.mem_append] at mem
    change x ∈ (ids s).filter (fun i => !a.val i) ↔ x ∈ (reference v s).accepted
    simp only [List.mem_filter,hx,true_and,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,hitR]
    exact ⟨fun hn => mem.resolve_right hn,fun ha hr => dis.2.2 x ha x hr rfl⟩
  · exact ⟨fun h => (hx (List.mem_filter.mp h).1).elim,fun h => (hx (acc h)).elim⟩

structure Result where
  calls : Nat
  rejected : IDs
  live : IDs
  accepted : IDs
  deriving Repr

def classify (s : Tree) (le : Oracle) : Result :=
  let l := loop (n s) (finish true s) (tie le)
  let h := loop (n s) (finish false s) (tie le)
  ⟨l.calls + h.calls, (ids s).filter h.val,
    (ids s).filter (fun x => l.val x && !h.val x),
    (ids s).filter (fun x => !l.val x)⟩

theorem classify_correct (s : Tree) (nd : (ids s).Nodup)
    {le : Oracle} {w : Weight} (r : Represents (ids s) le w) :
    let out := classify s le
    let spec := reference (Decision.encode (ids s) w) s
    out.calls ≤ 15552*(ids s).length ∧
    ∀ x ∈ ids s, (x ∈ out.rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ out.live ↔ x ∈ spec.live) ∧ (x ∈ out.accepted ↔ x ∈ spec.accepted) := by
  have endOK (m : Bool) := loop_correct (finish m s) (by simpa) (finish_size _ _)
    (le:=tie le) (w:=Decision.encode (ids s) w) (by rw [finish_ids]; exact tie_spec r)
    (Decision.strict _ _)
  simp only [Right,n,finish_ids] at endOK
  obtain ⟨dl,hl⟩ := endOK true
  obtain ⟨dh,hh⟩ := endOK false
  constructor
  · simp only [classify,n]; omega
  intro x hx
  obtain ⟨rj,ac,lv⟩ := recover nd (Decision.strict _ _) hl hh x hx
  simp only [classify,n,List.mem_filter,hx,true_and,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨rj,lv,ac⟩

/-- With an arbitrary weak order, use its ranks only in the specification. -/
theorem oracle_correct (s : Tree) (nd : (ids s).Nodup)
    (le : Oracle) (ord : WeakOrder (ids s) le) :
    let out := classify s le
    let spec := reference (Decision.encode (ids s) (ranks (ids s) le)) s
    out.calls ≤ 15552*(ids s).length ∧
    ∀ x ∈ ids s, (x ∈ out.rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ out.live ↔ x ∈ spec.live) ∧ (x ∈ out.accepted ↔ x ∈ spec.accepted) :=
  classify_correct s nd (represents ord)

end LinearMatroid.Two.Direct
