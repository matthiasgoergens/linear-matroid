import LinearMatroid.PacketPass

/-!
Packet pass accounting on arbitrary meld trees. All ranks are actual
occupancies. At a saturated node the scaled inequality itself controls
how many deletions can be successful, so empty pops are allowed in both
the original and the compressed trace.
-/
namespace LinearMatroid.LaminarPackets
open Offline Residual
open Forest (Tree ids eval won extend extendIds)

def extraCount : PacketTree → Nat
  | .nil => 0
  | .join s t => extraCount s + extraCount t
  | .step s b => extraCount s + b.p.extra.length

theorem packet_sizes {l : Bool} {v : Weight} {p : PacketTree} (g : valid l v p) :
    12*(ids (samp l p)).length ≤ (ids (orig p)).length + 24*cost p ∧
    (ids (orig p)).length ≤ 16*(ids (samp l p)).length + 15*cost p ∧
    48*extraCount p ≤ (ids (orig p)).length + 96*cost p := by
  induction p with
  | nil => simp [samp,orig,cost,ids,extraCount]
  | join s t hs ht =>
    rw [valid] at g
    specialize hs g.1
    specialize ht g.2
    simp only [samp,orig,ids,cost,extraCount,List.length_append]
    omega
  | step s b ih =>
    rw [valid] at g
    specialize ih g.1
    have := g.2.overhead
    have := g.2.packets
    simp only [orig,samp,cost,extraCount,(extendIds ..).length_eq,Pack.sample,
      List.length_append]
    omega

/-- Each hit on a main representative gives exactly five certificates.
An auxiliary loss may have to be charged without credit. -/
theorem packet_credit {l : Bool} {v : Weight} {p : PacketTree} (g : valid l v p) (a : Test) :
    if l then 5*(ids (samp l p)).length ≤
      5*(ids (samp l p)).countP a + (marks a p).length + 5*extraCount p
    else 5*(ids (samp l p)).countP a = (marks a p).length := by
  induction p with
  | nil => simp [samp,marks,ids,extraCount]
  | join s t hs ht =>
    rw [valid] at g
    specialize hs g.1
    specialize ht g.2
    simp only [samp,marks,ids,extraCount,List.length_append,List.countP_append]
    cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs ht ⊢ <;> omega
  | step s b ih =>
    rw [valid] at g
    specialize ih g.1
    have hu := g.2.extras
    have h := g.2.many a
    have he := List.countP_le_length (l:=b.p.extra) (p:=a)
    have hc : if l then b.p.main.countP (hits l a) + b.p.main.countP a = b.p.main.length
        else b.p.main.countP (hits l a) = b.p.main.countP a := by
      generalize b.p.main = xs
      cases l <;> induction xs with
      | nil => simp
      | cons x xs ih =>
        cases hx : a x <;> simp [hits,hx] at ih ⊢ <;> omega
    simp only [samp,marks,extraCount,(extendIds ..).length_eq,(extendIds ..).countP_eq,
      Pack.sample,List.length_append,List.countP_append]
    cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ih hc hu ⊢ <;> omega

/-- The difference between input size and final occupancy counts successful
pops. In low mode the sample loses at least (d−11h)/12 items. In high
mode it loses at most (d+11h)/12 items. The display avoids Nat subtraction. -/
theorem packet_ranks {l : Bool} {v : Weight} {p : PacketTree} (g : valid l v p) :
    let q := eval (fun _ => true) (orig p)
    let r := eval (fun _ => true) (samp l p)
    let n := (ids (orig p)).length
    let m := (ids (samp l p)).length
    if l then q ≤ 12*r ∧ n+12*r ≤ q+12*m+11*cost p
    else 12*r ≤ q ∧ q+12*m ≤ n+12*r+11*cost p := by
  induction p with
  | nil => simp [samp,orig,cost,ids,eval]
  | join s t hs ht =>
    rw [valid] at g
    specialize hs g.1
    specialize ht g.2
    simp only [samp,orig,ids,cost,eval,List.length_append]
    cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hs ht ⊢ <;> omega
  | step s b ih =>
    rw [valid] at g
    specialize ih g.1
    have hx := g.2.packets
    have hu := g.2.extras
    simp only [orig,samp,cost,(extendIds ..).length_eq,Forest.eval_extend,run_batch,
      List.countP_true, Pack.sample,List.length_append,rounded]
    cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ih hu ⊢ <;> omega

theorem packet_info {l : Bool} {v : Weight} {p : PacketTree} (g : valid l v p)
    (nd : (ids (orig p)).Nodup) (a : Test) :
    (ids (samp l p)).Nodup ∧ 12*(ids (samp l p)).length ≤ (ids (orig p)).length + 24*cost p ∧
    (marks a p).Nodup ∧ marks a p ⊆ ids (orig p) :=
  ⟨(parts g a).1.2 nd,(packet_sizes g).1,(parts g a).2.2 nd,(parts g a).2.1⟩

theorem packet_progress {l : Bool} {v : Weight} {p : PacketTree} {a : Test}
    (g : valid l v p) (few : 2048*cost p ≤ (ids (orig p)).length)
    (orient : if l then 2*eval (fun _ => true) (orig p) ≤ (ids (orig p)).length
              else (ids (orig p)).length ≤ 2*eval (fun _ => true) (orig p))
    (rank : (ids (samp l p)).countP a = eval (fun _ => true) (samp l p)) :
    (ids (orig p)).length + 96*(ids (samp l p)).length ≤ 96*(marks a p).length := by
  have h := packet_ranks g
  have u := packet_credit g a
  have := packet_sizes g
  cases l <;> simp only [Bool.false_eq_true, ite_false, ite_true] at orient h u <;> omega

end LinearMatroid.LaminarPackets
