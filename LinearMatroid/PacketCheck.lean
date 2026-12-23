import LinearMatroid.PacketVolume
import LinearMatroid.ForestRank

/-!
Uncompressed packet passes. These statements cover the checks on the
final marked labels and the sample pop schedule in check_laminar.py.
They apply to arbitrary packet trees, with no minimum batch size.
-/

namespace LinearMatroid.LaminarPackets
open Offline
open Forest (ids eval won reference)

/-- No original batch requests more pops than arrivals plus live input. -/
def FullFits : PacketTree → Prop
  | .nil => True
  | .join s t => FullFits s ∧ FullFits t
  | .step s b => FullFits s ∧ b.k ≤ eval (fun _ => true) (orig s) + b.xs.length

/-- Every low-rank batch has enough live representatives for floor(k/12). -/
def LowFits : PacketTree → Prop
  | .nil => True
  | .join s t => LowFits s ∧ LowFits t
  | .step s b => LowFits s ∧ b.k / 12 ≤ eval (fun _ => true) (samp true s) + b.p.sample.length

theorem low_fits {v : Weight} {p : PacketTree}
    (g : valid true v p) (h : FullFits p) : LowFits p := by
  induction p with
  | nil => trivial
  | join s t hs ht => exact ⟨hs g.1 h.1, ht g.2 h.2⟩
  | step s b ih =>
    refine ⟨ih g.1 h.1, ?_⟩
    have rank := packet_ranks g.1
    have full := h.2
    have size := g.2.packets
    have extras := g.2.extras
    simp only [ite_true, Pack.sample, List.length_append] at rank extras ⊢
    omega

def popRequests : PacketTree → Nat
  | .nil => 0
  | .join s t => popRequests s + popRequests t
  | .step s b => popRequests s + b.k

theorem full_balance {p : PacketTree} (h : FullFits p) :
    popRequests p + eval (fun _ => true) (orig p) = (ids (orig p)).length := by
  induction p with
  | nil => rfl
  | join s t hs ht =>
    specialize hs h.1
    specialize ht h.2
    simp only [popRequests,orig,ids,eval,List.length_append]
    omega
  | step s b ih =>
    specialize ih h.1
    have full := h.2
    simp only [popRequests,orig,Forest.eval_extend,run_batch,List.countP_true,
      (Forest.extendIds ..).length_eq,List.length_append]
    omega

/-- The checker's progress test rearranged to avoid truncated subtraction.
Both directions include equality at half rank. -/
theorem check_progress {l : Bool} {v : Weight} {p : PacketTree} {a : Test}
    (g : valid l v p) (h : FullFits p)
    (orient : if l then (ids (orig p)).length ≤ 2*popRequests p
              else 2*popRequests p ≤ (ids (orig p)).length)
    (rank : (ids (samp l p)).countP a = eval (fun _ => true) (samp l p)) :
    (ids (orig p)).length + 48*(ids (samp l p)).length ≤
      48*((marks a p).length + 17*cost p) := by
  have balance := full_balance h
  have ranks := packet_ranks g
  have credit := packet_credit g a
  have sizes := packet_sizes g
  cases l <;> simp only [Bool.false_eq_true, ite_false, ite_true] at orient ranks credit <;> omega

/-- Use the live sample bag itself as the mask, as in the independent
checker. Every marked occurrence is distinct and has the claimed status
in the live original bag. The progress bound is conditional on orientation. -/
theorem check_marks {l : Bool} {v : Weight} {p : PacketTree}
    (g : valid l v p) (h : FullFits p) (nd : (ids (orig p)).Nodup) (inj : injective v) :
    let a : Test := fun x => decide (v x ∈ (reference v (samp l p)).live)
    (marks a p).Nodup ∧ marks a p ⊆ ids (orig p) ∧
    (∀ x ∈ marks a p, v x ∈ (reference v (orig p)).live ↔ l = false) ∧
    ((if l then (ids (orig p)).length ≤ 2*popRequests p
      else 2*popRequests p ≤ (ids (orig p)).length) →
      (ids (orig p)).length + 48*(ids (samp l p)).length ≤
        48*((marks a p).length + 17*cost p)) := by
  intro a
  have ans : ∀ x ∈ ids (samp l p), a x = true ↔ won v (samp l p) x := by
    intro x _
    simp only [a,decide_eq_true_eq,Forest.won_live]
  obtain ⟨nds,_,dm,sm⟩ := packet_info g nd a
  refine ⟨dm,sm,?_,fun orient => check_progress g h orient (Forest.rank_count nds inj ans)⟩
  intro x hx
  exact (Forest.won_live v (orig p) x).symm.trans (certify g nd inj ans x hx)

end LinearMatroid.LaminarPackets
