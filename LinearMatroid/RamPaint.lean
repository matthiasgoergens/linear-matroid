import LinearMatroid.RamBasic
import LinearMatroid.TwoPack

/-! Metered path colours. Here w is a lookup of a cached local position.
The charge reserves 1,000,000 steps per lookup. A sweep visits all
path cells (including those with an empty live bag) and scans each
live bag once, computing length and threshold count together. -/
namespace LinearMatroid.Ram
open Offline Two TwoEndpoints
open Two.PathProof (Shade c)

private def threshold (w : Weight) (t : Nat) : IDs → Run (Nat × Nat)
  | [] => ⟨(0,0),10⟩
  | x::xs =>
    let r := threshold w t xs
    let d := if w x < t then 1 else 0
    ⟨(r.val.1+1,r.val.2+d),r.steps+1000000+40⟩

private theorem threshold_spec (w : Weight) (t : Nat) (xs : IDs) :
    (threshold w t xs).val = (xs.length,xs.countP (cheap w t)) ∧
    (threshold w t xs).steps = 10 + 1000040*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    by_cases h : w x < t <;> simp [threshold,ih.1,ih.2,cheap,h] <;> omega

/-- The per-node budget covers a destructured triple and counts record,
act arithmetic, record allocation and the loop branch. -/
private def sweep (w : Weight) (t : Nat) : Path → Counts → Run Counts
  | [], a => ⟨a,10⟩
  | (xs,k,j)::v, a =>
    let b := threshold w t xs
    let r := sweep w t v (act a b.val.1 b.val.2 k j)
    ⟨r.val,b.steps+r.steps+100⟩

private theorem sweep_spec (v : Path) (w : Weight) (t : Nat) (a : Counts) :
    (sweep w t v a).val = pathEval (cheap w t) v a ∧
    (sweep w t v a).steps = 10 + 110*v.length + 1000040*(PathProof.labels v).length := by
  induction v generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons e v ih =>
    obtain ⟨xs,k,j⟩ := e
    simp only [sweep,(threshold_spec w t xs).1,(threshold_spec w t xs).2,
      (ih _).1,(ih _).2,pathEval,List.foldl_cons,PathProof.labels,List.flatMap_cons,
      List.length_cons,List.length_append]
    exact ⟨trivial,by omega⟩

def endpoints (v : Path) (m : Nat) (w : Weight) : Run Counts :=
  let r := sweep w 0 v ⟨m,0,m,0⟩
  ⟨r.val,r.steps+30⟩

@[simp] theorem endpoints_val (v : Path) (m : Nat) (w : Weight) :
    (endpoints v m w).val = c v m m (cheap w 0) :=
  (sweep_spec v w 0 ⟨m,0,m,0⟩).1

theorem endpoints_steps (v : Path) (m : Nat) (w : Weight) :
    (endpoints v m w).steps ≤ 10^10*(v.length+(PathProof.labels v).length+1) := by
  simp only [endpoints,(sweep_spec v w _ _).2]
  omega

/-- The four endpoint simulations are evaluated once each. They
supply both counters, even if several tests inspect the same one. -/
def colour (v : Path) (m : Nat) (w : Weight) (x : Nat) : Run Shade :=
  let t := w x
  let lo := sweep w t v ⟨m,0,0,0⟩
  let hi := sweep w (t+1) v ⟨m,0,0,0⟩
  let lo' := sweep w t v ⟨m,0,m,0⟩
  let hi' := sweep w (t+1) v ⟨m,0,m,0⟩
  let shade : Shade :=
    if lo.val.accepted < hi.val.accepted then .aa
    else if lo'.val.rejected < hi'.val.rejected then .rr
    else if lo.val.rejected < hi.val.rejected then
      if lo'.val.accepted < hi'.val.accepted then .ra else .rl
    else if lo'.val.accepted < hi'.val.accepted then .la else .ll
  ⟨shade,lo.steps+hi.steps+lo'.steps+hi'.steps+1000000+120⟩

@[simp] theorem colour_val (v : Path) (m : Nat) (w : Weight) (x : Nat) :
    (colour v m w x).val = Packing.paint v m w x := by
  simp only [colour,(sweep_spec v w _ _).1,Packing.paint,PathProof.A,PathProof.R,
    PathProof.before,PathProof.after,c]
  rfl

theorem colour_steps (v : Path) (m : Nat) (w : Weight) (x : Nat) :
    (colour v m w x).steps ≤ 10^10*(v.length+(PathProof.labels v).length+1) := by
  simp only [colour,(sweep_spec v w _ _).2]
  omega

end LinearMatroid.Ram
