import LinearMatroid.TwoQuotaRun
import LinearMatroid.TwoFlat
import LinearMatroid.Signed

/-! Direct, comparison-only optimisation from flat laminar rules.
The fixed-size interface assumes the desired size is feasible. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison
open TwoFamily (Rule Laminar Allows Attainable Member buildTree)

def flat (xs : IDs) (rs : List Rule) (k : Nat) (le : Oracle) : Work IDs :=
  if xs.isEmpty then ⟨[],0⟩ else quotas (buildTree xs rs) k le

variable {xs : IDs} {rs : List Rule} {k : Nat}

private theorem validTree (nd : xs.Nodup) (ne : xs ≠ []) (lam : Laminar xs rs)
    (f : Attainable xs rs k) : TwoFamily.Represents xs xs rs (buildTree xs rs) := by
  apply TwoFamily.buildTree_spec nd ne lam
  obtain ⟨a,h,_⟩ := f
  intro r hr empty
  have z : (xs.filter a).countP r.mem = 0 :=
    List.countP_eq_zero.mpr (fun x hx => empty x (List.mem_filter.mp hx).1)
  rw [←z]
  exact h r hr

theorem flat_correct (nd : xs.Nodup) (lam : Laminar xs rs) (f : Attainable xs rs k)
    {le : Oracle} {w : Weight} (r : Represents xs le w) :
    let out := flat xs rs k le
    out.calls ≤ 7776*xs.length ∧ Member xs rs k out.val ∧
      ∀ b, Member xs rs k b →
        (b.map w).sum ≤ (out.val.map w).sum ∧
        ∀ t, Quota.above t (b.map w) ≤ Quota.above t (out.val.map w) := by
  by_cases ne : xs = []
  · subst xs
    obtain ⟨a,h,e⟩ := f
    refine ⟨Nat.le_refl _,⟨List.Subset.refl _,.nil,h,e⟩,fun b hb => ?_⟩
    have eq := List.eq_nil_of_subset_nil hb.1
    subst b
    exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
  have rep := validTree nd ne lam f
  obtain ⟨m,h,e⟩ := f
  have feas : TwoExchange.Basis (buildTree xs rs) k (xs.filter m) :=
    ⟨rep.complete m (TwoFamily.root_iff.mpr h),e⟩
  have sub := rep.perm.subset
  obtain ⟨cost,best,dom⟩ := quotas_correct _ k (rep.perm.nodup_iff.mpr nd)
    ⟨_,feas⟩ (le:=le) (w:=w) (fun x hx y hy => r x (sub hx) y (sub hy))
  simp only [flat,List.isEmpty_iff,ne,ite_false]
  rw [rep.perm.length_eq] at cost
  exact ⟨cost,(TwoFamily.member_iff nd rep k _).mpr best,
    fun b hb => dom b ((TwoFamily.member_iff nd rep k b).mp hb)⟩

theorem flat_oracle (nd : xs.Nodup) (lam : Laminar xs rs) (f : Attainable xs rs k)
    (le : Oracle) (ord : WeakOrder xs le) :
    let out := flat xs rs k le
    out.calls ≤ 7776*xs.length ∧ Member xs rs k out.val ∧
      ∀ b, Member xs rs k b → Dominates xs le out.val b := by
  obtain ⟨cost,ok,dom⟩ := flat_correct nd lam f (represents ord)
  exact ⟨cost,ok,fun b hb => dominance ord ok.1 hb.1 (dom b hb).2⟩

theorem flat_signed (nd : xs.Nodup) (lam : Laminar xs rs) (f : Attainable xs rs k)
    (w : Nat → Int) :
    let out := flat xs rs k (fun x y => decide (w x ≤ w y))
    out.calls ≤ 7776*xs.length ∧ Member xs rs k out.val ∧
      ∀ b, Member xs rs k b → (b.map w).sum ≤ (out.val.map w).sum := by
  have r : Represents xs (fun x y => decide (w x ≤ w y)) (Signed.offset xs w) := by
    intro x hx y hy
    exact decide_eq_true_iff.trans (Signed.ordered xs w hx hy).symm
  obtain ⟨cost,ok,dom⟩ := flat_correct nd lam f r
  exact ⟨cost,ok,fun b hb => Signed.sum_le w hb.1 ok.1
    (hb.2.2.2.trans ok.2.2.2.symm) (dom b hb).1⟩

def largest (xs : IDs) (rs : List Rule) :=
  if xs.isEmpty then 0 else TwoCompile.upper (buildTree xs rs)

theorem largest_spec (nd : xs.Nodup) (lam : Laminar xs rs) (f : ∃ j, Attainable xs rs j) :
    Attainable xs rs (largest xs rs) ∧ ∀ j, Attainable xs rs j → j ≤ largest xs rs := by
  obtain ⟨j,h⟩ := f
  by_cases ne : xs = []
  · subst xs
    obtain ⟨a,h,_⟩ := h
    refine ⟨⟨a,h,rfl⟩,?_⟩
    rintro i ⟨_,_,e⟩
    simp at e
    omega
  have rep := validTree nd ne lam h
  obtain ⟨ok,l,u⟩ := (TwoFamily.attainable_iff nd rep j).mp h
  simp only [largest,List.isEmpty_iff,ne,ite_false]
  exact ⟨(TwoFamily.attainable_iff nd rep _).mpr ⟨ok,Nat.le_trans l u,Nat.le_refl _⟩,
    fun i hi => ((TwoFamily.attainable_iff nd rep i).mp hi).2.2⟩

end LinearMatroid.Two.Direct
