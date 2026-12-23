import LinearMatroid.PacketPass
namespace LinearMatroid.LaminarPackets
open Offline
open Forest (PlanTree ids extendIds)

/-- The batching phase did not have to expose any cross-packet order.
Each new sample uses at most 28 comparisons per original label.
The input and output trees have identical full (unsampled) semantics. -/
theorem repack (l : Bool) (p : PlanTree) (K : Worlds) :
    Can K (fun J => ∃ u : PacketTree, orig u = Forest.orig p ∧ cost u = Forest.cost p ∧
      ∀ v, J v → valid l v u) (28*(ids (Forest.orig p)).length) := by
  induction p generalizing K with
  | nil => exact .leaf ⟨.nil,rfl,rfl,fun _ _ => trivial⟩
  | join p q hp hq =>
    rw [Forest.orig,Forest.ids,List.length_append,Nat.mul_add]
    apply (hp K).bind
    intro J _ a
    obtain ⟨u,e,c,h⟩ := a
    apply (hq J).bind (m := 0)
    intro L sj b
    obtain ⟨v,f,d,g⟩ := b
    exact .leaf ⟨.join u v,by simp [orig,e,f],by simp [cost,Forest.cost,c,d],
      fun w hw => ⟨h w (sj w hw),g w hw⟩⟩
  | step p b ih =>
    rw [Forest.orig,(extendIds ..).length_eq,List.length_append,Nat.mul_add]
    apply (ih K).bind
    intro J _ a
    obtain ⟨u,e,c,h⟩ := a
    apply (packet_queries l J b.g.xs).bind (m := 0)
    intro L sj z
    obtain ⟨pkt,g⟩ := z
    exact .leaf ⟨.step u ⟨b.g.xs,b.k,pkt⟩,by simp [orig,e],by simp [cost,Forest.cost,c],
      fun w hw => ⟨h w (sj w hw),g w hw⟩⟩

end LinearMatroid.LaminarPackets
