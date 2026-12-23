import LinearMatroid.RamLists
import LinearMatroid.RamBags

/-! Detachment and terminal packing with the local key-reading budget
of RamBags. The path can have many more steps than it has labels.
Each step pays for copying the existing path, both growing output lists,
and evaluating the side tree. Fixed frame charges cover field accesses,
calls, stack management, and the new records. -/
namespace LinearMatroid.Ram
open Offline Two Two.Direct Two.Direct.WalkMeter

def detach (w : Weight) : Wrap → Run (IDs × IDs × Path)
  | .nil => ⟨([],[],[]),16⟩
  | .step u t k j =>
    let p := detach w u
    let b := refEval w t
    let r := append p.val.1 b.val.rejected
    let a := append p.val.2.1 b.val.accepted
    let v := snoc (b.val.live,k,j) p.val.2.2
    ⟨(r.val,a.val,v.val),p.steps+b.steps+r.steps+a.steps+v.steps+128⟩

@[simp] theorem detach_val (w : Weight) (u : Wrap) :
    (detach w u).val = Packing.sides w u := by
  induction u with
  | nil => rfl
  | step u t k j ih =>
    simp only [detach,Packing.sides,ih,append_val,snoc_val,refEval_val]

theorem detached_size (w : Weight) (u : Wrap) :
    let p := (detach w u).val
    p.1.length + p.2.1.length + (PathProof.labels p.2.2).length = (labels u).length ∧
    p.2.2.length ≤ span u := by
  have h := sides_size w u
  rw [detach_val]
  rcases e : Packing.sides w u with ⟨r,a,v⟩
  rw [e] at h
  exact h

theorem detach_steps (w : Weight) {u : Wrap} (h : (labels u).length ≤ 8192) :
    (detach w u).steps ≤ (span u+1)*(10^26+100*span u) := by
  induction u with
  | nil => simp [detach,span]
  | step u t k j ih =>
    rw [labels,List.length_append] at h
    specialize ih (by omega)
    have b := refEval_steps w (s:=t) (by omega)
    have r := append_steps (detach w u).val.1 (refEval w t).val.rejected
    have a := append_steps (detach w u).val.2.1 (refEval w t).val.accepted
    have v := snoc_steps ((refEval w t).val.live,k,j) (detach w u).val.2.2
    obtain ⟨l,d⟩ := detached_size w u
    have sl := span_labels u
    let cap := 10^26+100*(span u + mass t + 1)
    have prior : (detach w u).steps ≤ (span u+1)*cap :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ (by unfold cap; omega))
    have side : (refEval w t).steps ≤ mass t * cap :=
      Nat.le_trans b (Nat.mul_le_mul_left _ (by unfold cap; omega))
    rw [detach,span]
    change _ ≤ (span u + mass t + 1 + 1) * cap
    rw [show span u + mass t + 1 + 1 = (span u + 1) + mass t + 1 by omega,
      Nat.add_mul,Nat.one_mul,Nat.add_mul]
    have rem : 100*span u + 256 ≤ cap := by unfold cap; omega
    simp only
    omega

/-- Record lengths come from explicit scans. The new tree has exactly
two batches, two empty children, and a join. -/
def isolateRun (w : Weight) (r a : IDs) : Run Tree :=
  let x := cachedSort w r
  let y := cachedSort w a
  let i := scanLen r
  let j := scanLen a
  ⟨.join (.batch .nil x.val i.val 0) (.batch .nil y.val 0 j.val),
    x.steps+y.steps+i.steps+j.steps+128⟩

@[simp] theorem isolateRun_val (w : Weight) (r a : IDs) :
    (isolateRun w r a).val = Packing.arrangeLocal w (isolate r a) := by
  simp only [isolateRun,cachedSort_val,(scanLen_spec r).1,(scanLen_spec a).1,
    isolate,Packing.arrangeLocal]

theorem isolateRun_steps (w : Weight) {r a : IDs} (hr : r.length ≤ 8192)
    (ha : a.length ≤ 8192) : (isolateRun w r a).steps ≤ 10^24 := by
  have := cachedSort_steps w hr
  have := cachedSort_steps w ha
  simp only [isolateRun,(scanLen_spec r).2,(scanLen_spec a).2]
  omega

def terminalRun (w : Weight) (s : Tree) : Run Tree :=
  let b := refEval w s
  let d := isolateRun w b.val.rejected b.val.accepted
  let l := cachedSort w b.val.live
  ⟨.batch d.val l.val 0 0,b.steps+d.steps+l.steps+96⟩

@[simp] theorem terminalRun_val (w : Weight) (s : Tree) :
    (terminalRun w s).val = packTerminal w s := by
  simp only [terminalRun,isolateRun_val,refEval_val,cachedSort_val,packTerminal,
    Packing.arrangeLocal]

theorem terminalRun_steps (w : Weight) {s : Tree} (h : n s ≤ 8192) :
    (terminalRun w s).steps ≤ (mass s+1)*10^26 := by
  have b := refEval_steps w h
  have size : (TwoHeap.BagIds (refEval w s).val).length = n s := by
    rw [refEval_val]; exact (TwoHeap.partition w s).length_eq
  simp only [TwoHeap.BagIds,List.length_append] at size
  have d := isolateRun_steps w (r:=(refEval w s).val.rejected)
    (a:=(refEval w s).val.accepted) (by omega) (by omega)
  have l := cachedSort_steps w (xs:=(refEval w s).val.live) (by omega)
  simp only [terminalRun]
  omega

end LinearMatroid.Ram
