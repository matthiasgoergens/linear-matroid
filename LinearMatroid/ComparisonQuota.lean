import LinearMatroid.Comparison
import LinearMatroid.Signed
import LinearMatroid.TwoFlat

/-! A uniform comparison-only statement for upper quotas and for
fixed-size interval quotas. Only the optional scoring corollary
requires any representation of the priorities as numbers. -/
namespace LinearMatroid.Comparison
open Offline Decision

def Optimal (xs : IDs) (ok : IDs → Prop) (le : Oracle) (a : Test) :=
  let chosen := xs.filter a
  ok chosen ∧ ∀ b : Test, ok (xs.filter b) →
    (xs.filter b).length ≤ chosen.length ∧ Dominates xs le chosen (xs.filter b)

def Solves (xs : IDs) (ok : IDs → Prop) (n : Nat) (c : Code) :=
  localTo xs c ∧ depth c ≤ n ∧
  ∀ le : Oracle, WeakOrder xs le →
    (run le c).1 ≤ n ∧ Optimal xs ok le (run le c).2

/-- Optional scoring interpretation for the same program, allowing negatives. -/
def Scores (xs : IDs) (ok : IDs → Prop) (c : Code) :=
  ∀ w : Nat → Int,
    let a := (run (fun x y => decide (w x ≤ w y)) c).2
    let chosen := xs.filter a
    ok chosen ∧ ∀ b : Test, ok (xs.filter b) →
      (xs.filter b).length ≤ chosen.length ∧
      ((xs.filter b).length = chosen.length →
        ((xs.filter b).map w).sum ≤ (chosen.map w).sum)

/-- The natural-number theorem is used twice, with two different
representations. Neither is supplied to the executable. -/
theorem of_numeric {xs : IDs} {ok : IDs → Prop} {c : Code} {n : Nat}
    (loc : localTo xs c) (cost : depth c ≤ n)
    (best : ∀ w : Weight, let a := xs.filter (execute w c)
      ok a ∧ ∀ b : Test, ok (xs.filter b) →
        (xs.filter b).length ≤ a.length ∧
        ((xs.filter b).map w).sum ≤ (a.map w).sum ∧
        ∀ t, Quota.above t ((xs.filter b).map w) ≤ Quota.above t (a.map w)) :
    Solves xs ok n c ∧ Scores xs ok c := by
  constructor
  · refine ⟨loc,cost,fun le ord => ⟨Nat.le_trans (bound le c) cost,?_⟩⟩
    rw [simulate loc (represents ord)]
    obtain ⟨feas,dom⟩ := best (ranks xs le)
    refine ⟨feas,fun b hb => ?_⟩
    obtain ⟨card,_,th⟩ := dom b hb
    exact ⟨card,dominance ord List.filter_sublist.subset List.filter_sublist.subset th⟩
  · intro w
    have repr : Represents xs (fun x y => decide (w x ≤ w y)) (Signed.offset xs w) := by
      intro x hx y hy
      exact decide_eq_true_iff.trans (Signed.ordered xs w hx hy).symm
    rw [simulate loc repr]
    obtain ⟨feas,dom⟩ := best (Signed.offset xs w)
    refine ⟨feas,fun b hb => ?_⟩
    obtain ⟨card,score,_⟩ := dom b hb
    exact ⟨card,fun eq => Signed.sum_le (xs:=xs) w List.filter_sublist.subset List.filter_sublist.subset eq score⟩

theorem upper (xs : IDs) (rs : List Family.Rule) (nd : xs.Nodup) (lam : Family.Laminar xs rs) :
    ∃ c, Solves xs (Family.Allows rs) (65536*xs.length) c ∧ Scores xs (Family.Allows rs) c := by
  obtain ⟨c,l,d,b⟩ := Family.linear xs rs nd lam
  exact ⟨c,of_numeric l d b⟩

def fixed (rs : List TwoFamily.Rule) (k : Nat) (ys : IDs) :=
  TwoFamily.Allows rs ys ∧ ys.length = k

theorem intervals (xs : IDs) (rs : List TwoFamily.Rule) (k : Nat) (nd : xs.Nodup)
    (lam : TwoFamily.Laminar xs rs) (feas : TwoFamily.Attainable xs rs k) :
    ∃ c, Solves xs (fixed rs k) (7776*xs.length) c ∧ Scores xs (fixed rs k) c := by
  obtain ⟨c,l,d,b⟩ := TwoFamily.linear xs rs k nd lam feas
  refine ⟨c,of_numeric l d ?_⟩
  intro w
  obtain ⟨ok,len,dom⟩ := b w
  refine ⟨⟨ok,len⟩,fun y hy => ?_⟩
  exact ⟨Nat.le_of_eq (hy.2.trans len.symm),dom y hy.1 hy.2⟩

end LinearMatroid.Comparison
