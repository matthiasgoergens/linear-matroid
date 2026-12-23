import LinearMatroid.TwoFlat

/-! Decide feasibility before querying priorities. The hierarchy contains
no node for an empty support, so check such rules separately. -/
namespace LinearMatroid.TwoFamily
open Offline

private def emptyCheck (xs : IDs) (rs : List Rule) : Bool :=
  rs.all fun r => decide ((xs.all fun i => !r.mem i) = true → r.lo = 0)

private theorem emptyCheck_iff (xs : IDs) (rs : List Rule) :
    emptyCheck xs rs = true ↔ EmptyOK xs rs := by
  simp only [emptyCheck,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,EmptyOK,Rule.ok,Nat.zero_le,and_true,Nat.le_zero]

def feasible (xs : IDs) (rs : List Rule) (k : Nat) : Bool :=
  emptyCheck xs rs &&
    if xs.isEmpty then decide (k = 0) else
      let t := buildTree xs rs
      TwoCompile.viable t && decide (TwoCompile.lower t ≤ k ∧ k ≤ TwoCompile.upper t)

theorem feasible_iff {xs : IDs} {rs : List Rule} {k : Nat}
    (nd : xs.Nodup) (lam : Laminar xs rs) :
    feasible xs rs k = true ↔ Attainable xs rs k := by
  rw [feasible,Bool.and_eq_true,emptyCheck_iff]
  by_cases ne : xs = []
  · subst xs
    simp [Attainable,Allows,EmptyOK]
    exact fun _ => eq_comm
  simp only [List.isEmpty_iff,ne,ite_false,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,h⟩
    exact (attainable_iff nd (buildTree_spec nd ne lam ok) k).mpr h
  · intro h
    have ok : EmptyOK xs rs := by
      obtain ⟨a,allowed,_⟩ := h
      intro r hr empty
      have z : (xs.filter a).countP r.mem = 0 :=
        List.countP_eq_zero.mpr (fun _ hx => empty _ (List.mem_filter.mp hx).1)
      rw [←z]
      exact allowed r hr
    exact ⟨ok,(attainable_iff nd (buildTree_spec nd ne lam ok) k).mp h⟩

end LinearMatroid.TwoFamily
