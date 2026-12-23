import LinearMatroid.RamPack

/-! Padded RAM costs for path compression with cached incoming live size.
The innermost side comes first in the summary. Passing the suffix down
the path lets us cons each step exactly once, even if all sides are empty.
Each nonempty frame pays for three calls, a cons, projections and returns.
No operation traverses the incoming base tree. -/
namespace LinearMatroid.Ram
open Offline Two Two.Direct Two.Direct.WalkMeter

/-- Prepend the side results to the supplied suffix. The only list
copies are the rejected and accepted labels of the current side. -/
def detachOnto (w : Weight) : Wrap → IDs → IDs → Path → Run (IDs × IDs × Path)
  | .nil, r, a, v => ⟨(r,a,v),24⟩
  | .step u t k j, r, a, v =>
    let b := refEval w t
    let x := append b.val.rejected r
    let y := append b.val.accepted a
    let p := detachOnto w u x.val y.val ((b.val.live,k,j)::v)
    ⟨p.val,b.steps+x.steps+y.steps+p.steps+128⟩

theorem detachOnto_val (w : Weight) (u : Wrap) (r a : IDs) (v : Path) :
    (detachOnto w u r a v).val =
      let p := Packing.sides w u
      (p.1 ++ r,p.2.1 ++ a,p.2.2 ++ v) := by
  induction u generalizing r a v with
  | nil => rfl
  | step u t k j ih =>
    simp [detachOnto,ih,Packing.sides]

theorem detachOnto_steps (w : Weight) {u : Wrap} (h : (labels u).length ≤ 8192)
    (r a : IDs) (v : Path) :
    (detachOnto w u r a v).steps ≤ 10^26*(span u+1) := by
  induction u generalizing r a v with
  | nil => simp [detachOnto,span]
  | step u t k j ih =>
    rw [labels,List.length_append] at h
    have size := (TwoHeap.partition w t).length_eq
    simp only [TwoHeap.BagIds,List.length_append] at size
    have b := refEval_steps w (s:=t) (by omega)
    have x := append_steps (refEval w t).val.rejected r
    have y := append_steps (refEval w t).val.accepted a
    specialize ih (by omega) (append (refEval w t).val.rejected r).val
      (append (refEval w t).val.accepted a).val (((refEval w t).val.live,k,j)::v)
    simp only [detachOnto,span,refEval_val,Nat.reducePow] at *
    omega

def compressFast (w : Weight) (s : Tree) (m : Nat) (u : Wrap) : Run Tree :=
  let b := detachOnto w u [] [] []
  let v := b.val.2.2
  let p := paints v m w
  let e := endpoints v m w
  let t := rebuild w s b.val.1 b.val.2.1 p.val e.val.rejected e.val.accepted
  ⟨t.val,b.steps+p.steps+e.steps+t.steps+100⟩

theorem compressFast_val (w : Weight) (s : Tree) (u : Wrap) :
    (compressFast w s (Two.size s) u).val = (compress w s u).val := by
  simp [compressFast,detachOnto_val,compress,Two.size]

theorem compressFast_steps (w : Weight) (s : Tree) (m : Nat) {u : Wrap}
    (h : (labels u).length ≤ 8192) :
    (compressFast w s m u).steps ≤ 10^27*(span u+1) := by
  let b := (detachOnto w u [] [] []).val
  let v := b.2.2
  have eq : b = (detach w u).val := by simp [b,detachOnto_val]
  have ht := detached_size w u
  rw [←eq] at ht
  obtain ⟨l,t⟩ := ht
  change b.1.length + b.2.1.length + (PathProof.labels v).length = _ at l
  change v.length ≤ _ at t
  have e := endpoints_steps v m w
  have p := paints_steps v m w (by omega)
  have r := rebuild_steps w s b.1 b.2.1 (paints v m w).val
    (endpoints v m w).val.rejected (endpoints v m w).val.accepted
    (by rw [paints_val,List.length_map]; omega)
  have d := detachOnto_steps w h [] [] []
  change (detachOnto w u [] [] []).steps + (paints v m w).steps +
    (endpoints v m w).steps + (rebuild w s b.1 b.2.1 (paints v m w).val
      (endpoints v m w).val.rejected (endpoints v m w).val.accepted).steps + 100 ≤ _
  simp only [Nat.reducePow] at *
  omega

def packFast (w : Weight) (s : Tree) (m : Nat) (u : Wrap) : Run Tree :=
  match s,u with
  | _,.nil => ⟨s,32⟩
  | .nil,.step .nil t 0 0 => let b := terminalRun w t; ⟨b.val,b.steps+64⟩
  | _,_ => let b := compressFast w s m u; ⟨b.val,b.steps+64⟩

theorem packFast_val (w : Weight) (s : Tree) (u : Wrap) :
    (packFast w s (Two.size s) u).val = packPath w s u := by
  rw [←pack_val]
  unfold packFast pack
  split
  · rfl
  · rfl
  · split <;> first | exact compressFast_val w s u | grind

theorem packFast_steps (w : Weight) (s : Tree) (m : Nat) {u : Wrap}
    (h : (labels u).length ≤ 8192) :
    (packFast w s m u).steps ≤ 10^30*(span u+1) := by
  unfold packFast
  split
  · simp only [Nat.reducePow]; omega
  · rename_i t
    simp only [span,labels,List.nil_append] at h ⊢
    have := terminalRun_steps w (s:=t) h
    simp only [Nat.reducePow] at *
    omega
  · have := compressFast_steps w s m h
    simp only [Nat.reducePow] at *
    omega

end LinearMatroid.Ram
