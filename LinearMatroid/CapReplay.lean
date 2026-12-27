import LinearMatroid.HiddenExtrema
import LinearMatroid.CapBarrier

/-! Charge a change of stopping level to the deeper overflow.
A query with two completions has a short pivot replay. -/
namespace LinearMatroid.CapReplay

/-- Rates are counted on the depth scale, with no overflow at level zero.
The deeper stopping level gives a local error on the affected pair. -/
theorem deeper (a b : Nat) (A B : Nat → Nat) (t : Nat)
    (hit : 0 < a → t < A a)
    (stop : ∀ j, b < j → B j ≤ t)
    (ab : b < a) : B a < A a := by
  have := hit (by omega)
  have := stop a ab
  omega

/-- On one orientation each charged pair uses an erroneous endpoint.
The pairs have distinct addresses. -/
theorem distinctCharge {α : Type} [DecidableEq α]
    (pairs : List (α × α)) (err : List α)
    (disjoint : (pairs.flatMap (fun p => [p.1,p.2])).Nodup)
    (hit : ∀ p ∈ pairs, p.1 ∈ err ∨ p.2 ∈ err) :
    pairs.length ≤ err.length := by
  let pick : α × α → α := fun p => if p.1 ∈ err then p.1 else p.2
  have sub : pairs.map pick ⊆ err := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have := hit p hp
    unfold pick
    split <;> grind
  have nd : (pairs.map pick).Nodup := by
    clear hit sub
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons] at disjoint
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih disjoint.2.2⟩
      intro u
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp u
      have l : p.1 ∉ ps.flatMap (fun z => [z.1,z.2]) := by
        intro h
        exact disjoint.1 (List.mem_cons_of_mem _ h)
      have f : pick q ∈ ps.flatMap (fun z => [z.1,z.2]) := by
        apply List.mem_flatMap.mpr
        exact ⟨q,hq,by unfold pick; split <;> simp⟩
      rw [eq] at f
      unfold pick at f
      split at f
      · exact l f
      · exact disjoint.2.1 f
  simpa using nd.length_le_of_subset sub

/-- The total mean sensitivity is bounded by charging at least one
orientation, then using symmetry of the fair bit. -/
theorem twoSides (changes left right tapes bound : Nat)
    (cover : changes ≤ left + right) (same : left = right)
    (cost : left ≤ tapes*bound) : changes ≤ 2*tapes*bound := by
  rw [Nat.mul_assoc]
  omega

theorem replay (t m : Nat) (h : t+1 ≤ m) :
    (m+1) + (t+2) + (t+2) ≤ 3*(m+1) := by omega

end LinearMatroid.CapReplay
