import LinearMatroid.RamFlat
import LinearMatroid.RamDag

namespace LinearMatroid.Ram
open Offline Comparison
open TwoFamily (Rule Attainable Member)
open Two.Direct (Work)

/-- The factor 20 pays for invoking a complemented membership predicate.
The input supports are distinct-leaf reachability masks. -/
def dag (xs : IDs) (rs : List Rule) (k : Nat) (le : Oracle) : Run (Work IDs) :=
  let r := orientRules xs rs k
  let a := flat xs r.val k le
  ⟨a.val,r.steps+20*a.steps+48⟩

def dagMaximum (xs : IDs) (rs : List Rule) (le : Oracle) : Run (Work IDs) :=
  let k := dagRank xs rs
  let a := dag xs rs k.val le
  ⟨a.val,k.steps+a.steps+32⟩

variable {xs : IDs} {rs : List Rule} {k : Nat} {le : Oracle}

theorem dag_val (xs : IDs) (rs : List Rule) (k : Nat) (le : Oracle) :
    (dag xs rs k le).val = DagQuota.solve xs rs k le := by
  simp only [dag,orientRules_val,flat_val,DagQuota.solve]

theorem dag_correct (nd : xs.Nodup) (c : DagQuota.Compatible xs rs)
    (f : Attainable xs rs k) (ord : WeakOrder xs le) :
    let a := dag xs rs k le
    a.steps ≤ 10^50*((xs.length+1)*(rs.length+1))^4 ∧
    a.val.calls ≤ 35*xs.length ∧ Member xs rs k a.val.val ∧
      ∀ b, Member xs rs k b → Dominates xs le a.val.val b := by
  refine ⟨?_,by rw [dag_val]; exact DagQuota.solve_correct nd c f le ord⟩
  have a := flat_steps nd (DagQuota.laminar c k) (DagQuota.attainable_iff.mpr f) ord
  rw [show (DagQuota.rules xs rs k).length = rs.length from List.length_map _] at a
  have := orientRules_steps xs rs k
  have := Dag.scale xs.length rs.length
  have : rs.length+1 ≤ (xs.length+1)*(rs.length+1) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [dag,orientRules_val,Nat.reducePow] at a ⊢
  omega

theorem dagMaximum_correct (nd : xs.Nodup) (c : DagQuota.Compatible xs rs)
    (f : ∃ j, Attainable xs rs j) (ord : WeakOrder xs le) :
    let a := dagMaximum xs rs le
    let k := DagQuota.rank xs rs
    a.steps ≤ 10^51*(xs.length+1)*((xs.length+1)*(rs.length+1))^4 ∧
    a.val.calls ≤ 35*xs.length ∧ Member xs rs k a.val.val ∧
      (∀ j, Attainable xs rs j → j ≤ k) ∧
      ∀ b, Member xs rs k b → Dominates xs le a.val.val b := by
  obtain ⟨_,h⟩ := f
  obtain ⟨a,b,d,e⟩ := dag_correct nd c (DagQuota.rank_spec nd c h).1 ord
  simp only [dagMaximum,dagRank_val]
  refine ⟨?_,b,d,fun _ g => (DagQuota.rank_spec nd c g).2,e⟩
  have r := dagRank_steps xs rs nd
  have p : 0 < ((xs.length+1)*(rs.length+1))^4 :=
    Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_assoc] at r ⊢
  have : ((xs.length+1)*(rs.length+1))^4 ≤
      (xs.length+1)*((xs.length+1)*(rs.length+1))^4 := Nat.le_mul_of_pos_left _ (by omega)
  simp only [Nat.reducePow] at a ⊢
  omega

end LinearMatroid.Ram
