import LinearMatroid.TwoExecute
import LinearMatroid.TwoCompileRange

/-! Use the actual recursive evaluator for a hierarchy of quotas.
No assignment of numerical priorities is passed to the solver. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

def quotas (s : TwoExchange.Tree) (k : Nat) (le : Oracle) : Work IDs :=
  solve (TwoCompile.fixed s k) le

theorem quotas_correct (s : TwoExchange.Tree) (k : Nat)
    (nd : (TwoExchange.labels s).Nodup) (feas : ∃ b, TwoExchange.Basis s k b)
    {le : Oracle} {w : Weight} (r : Represents (TwoExchange.labels s) le w) :
    let out := quotas s k le
    out.calls ≤ 7776*(TwoExchange.labels s).length ∧ TwoCompile.Optimal s k w out.val := by
  obtain ⟨b,h⟩ := feas
  have a := loop_correct (TwoCompile.fixed s k) (by simpa) (TwoCompile.closed h)
    (le:=tie le) (w:=Decision.encode (TwoExchange.labels s) w)
    (by rw [TwoCompile.ids_fixed]; exact tie_spec r) (Decision.strict _ _)
  simp only [Right,n,TwoCompile.ids_fixed] at a
  simp only [quotas,solve,n,TwoCompile.ids_fixed]
  exact ⟨a.1,TwoCompile.optimal nd ⟨b,h⟩ a.2⟩

/-- Choose the maximum feasible size with no weight comparisons. -/
def maximum (s : TwoExchange.Tree) (le : Oracle) := quotas s (TwoCompile.upper s) le

theorem maximum_correct (s : TwoExchange.Tree) (nd : (TwoExchange.labels s).Nodup)
    (feas : TwoCompile.viable s = true) {le : Oracle} {w : Weight}
    (r : Represents (TwoExchange.labels s) le w) :
    let out := maximum s le
    out.calls ≤ 7776*(TwoExchange.labels s).length ∧
      TwoCompile.Optimal s (TwoCompile.upper s) w out.val :=
  quotas_correct s _ nd ((TwoCompile.feasible_iff ..).mpr
    ⟨feas,TwoCompile.range feas,Nat.le_refl _⟩) r

end LinearMatroid.Two.Direct
