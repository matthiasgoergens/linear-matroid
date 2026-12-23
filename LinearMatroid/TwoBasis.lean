import LinearMatroid.TwoPolynomial
import LinearMatroid.ComparisonQuota

/-! The upper-quota interface of FamilyRun, using the direct algorithm.
The earlier existence result supplies a mathematical witness to dominance
over smaller sets. No comparison tree is constructed or run by basis. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

def intervalsOf (rs : List Family.Rule) : List TwoFamily.Rule :=
  rs.map fun r => ⟨r.mem,0,r.cap⟩

def basis (xs : IDs) (rs : List Family.Rule) (le : Oracle) : Work Test :=
  let rules := intervalsOf rs
  let a := flat xs rules (largest xs rules) le
  ⟨fun x => decide (x ∈ a.val),a.calls⟩

/-- Charge the rule map, a separate pass to determine rank, the solve,
and applying the output mask once per input label. The front end for
fixed size already includes the upper traversal needed for rank. -/
def basisWork (xs : IDs) (rs : List Family.Rule) (le : Oracle) :=
  let rules := intervalsOf rs
  let k := largest xs rules
  rs.length + TwoFamily.frontWork xs rules k + flatWork xs rules k le +
    xs.length*((flat xs rules k le).val.length+1)

private theorem allows_iff (rs : List Family.Rule) (ys : IDs) :
    TwoFamily.Allows (intervalsOf rs) ys ↔ Family.Allows rs ys := by
  simp [TwoFamily.Allows,intervalsOf,TwoFamily.Rule.ok,Family.Allows]

theorem basis_polynomial (xs : IDs) (rs : List Family.Rule) (nd : xs.Nodup)
    (lam : Family.Laminar xs rs) (le : Oracle) (ord : WeakOrder xs le) :
    basisWork xs rs le ≤ rs.length + 2*flatPolynomial xs.length rs.length +
      xs.length*(xs.length+1) ∧
    (basis xs rs le).calls ≤ 35*xs.length ∧
    Optimal xs (Family.Allows rs) le (basis xs rs le).val := by
  let rules := intervalsOf rs
  let k := largest xs rules
  let a := flat xs rules k le
  have l : TwoFamily.Laminar xs rules := by
    simpa [TwoFamily.Laminar,rules,intervalsOf,List.map_map,Function.comp_def,
      TwoFamily.Rule.upper] using lam
  obtain ⟨_,⟨_,_,best⟩,_⟩ := Comparison.upper xs rs nd lam
  obtain ⟨_,ok,dom⟩ := best le ord
  obtain ⟨feas,maximal⟩ := largest_spec nd l
    ⟨_,_,(allows_iff rs _).mpr ok,rfl⟩
  obtain ⟨charge,queries,mem,win⟩ := flat_polynomial nd l feas ord
  have size : a.val.length ≤ xs.length := by
    rw [show a.val.length = k from mem.2.2.2]
    obtain ⟨b,_,e⟩ := feas
    exact Nat.le_trans (Nat.le_of_eq e.symm) (List.length_filter_le ..)
  refine ⟨?_,queries,?_⟩
  · have front := TwoFamily.frontWork_le xs rules k nd
    have fl : TwoFamily.frontBound xs.length rules.length ≤ flatPolynomial xs.length rules.length :=
      Nat.le_add_right _ _
    have d : rules.length = rs.length := List.length_map _
    have u := Nat.le_trans front fl
    rw [d] at charge u
    have v := Nat.mul_le_mul_left xs.length (Nat.add_le_add_right size 1)
    change rs.length + TwoFamily.frontWork xs rules k + flatWork xs rules k le +
      xs.length*(a.val.length+1) ≤ _
    change flatWork xs rules k le ≤ _ at charge
    omega
  · have p : (xs.filter (basis xs rs le).val).Perm a.val := by
      rw [List.perm_ext_iff_of_nodup (nd.filter _) mem.2.1]
      intro x
      change x ∈ xs.filter (fun i => decide (i ∈ a.val)) ↔ _
      simp only [List.mem_filter,decide_eq_true_eq]
      exact ⟨And.right,fun h => ⟨mem.1 h,h⟩⟩
    have chosen : Family.Allows rs (xs.filter (basis xs rs le).val) := by
      intro r hr
      rw [p.countP_eq]
      exact (allows_iff rs a.val).mp mem.2.2.1 r hr
    obtain ⟨lb,_⟩ := dom _ chosen
    have ub := maximal _ ⟨_,(allows_iff rs _).mpr ok,rfl⟩
    rw [p.length_eq,show a.val.length = k from mem.2.2.2] at lb
    have h := win _ ⟨List.filter_sublist.subset,nd.filter _,(allows_iff rs _).mpr ok,
      Nat.le_antisymm ub lb⟩
    refine ⟨chosen,fun b hb => ⟨?_,?_⟩⟩
    · rw [p.length_eq,show a.val.length = k from mem.2.2.2]
      exact maximal _ ⟨b,(allows_iff rs _).mpr hb,rfl⟩
    · intro u hu
      rw [p.countP_eq]
      exact Nat.le_trans ((dom b hb).2 u hu) (h u hu)

end LinearMatroid.Two.Direct
