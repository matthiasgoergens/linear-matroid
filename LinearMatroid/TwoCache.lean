import LinearMatroid.TwoOrder
import Std.Data.HashMap.Lemmas

/-! Index a sorted local block once, then answer position queries
without scanning the list or comparing input priorities again. -/
namespace LinearMatroid.Two.Direct
open Offline

private def indexFrom (i : Nat) : IDs → Std.HashMap Nat Nat
  | [] => ∅
  | x::xs => (indexFrom (i+1) xs).insert x i

private theorem lookup (ys : IDs) (i x : Nat) :
    (indexFrom i ys)[x]? = if x ∈ ys then some (i + ys.idxOf x) else none := by
  induction ys generalizing i with
  | nil => simp [indexFrom]
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp [indexFrom]
    · simp [indexFrom,Std.HashMap.getElem?_insert,h,Ne.symm h,ih,List.idxOf_cons,
        Nat.add_comm 1,Nat.add_assoc]

/-- A data result keeps the application of `indexed` separate from
lookups. Lean can eta-expand a bare function returning `Weight`,
which would build the table again for each query. -/
structure Index where
  table : Std.HashMap Nat Nat
  n : Nat

def indexed (ys : IDs) : Index := ⟨indexFrom 0 ys, ys.length⟩

/-- Use the first index of a label, just like List.idxOf. Missing
labels follow the local block in increasing label order. -/
def Index.lookup (idx : Index) (x : Nat) : Nat :=
  idx.table.getD x (idx.n+x)

theorem indexed_eq (ys : IDs) : (indexed ys).lookup = positions ys := by
  funext x
  by_cases h : x ∈ ys <;>
    simp [indexed,Index.lookup,positions,Std.HashMap.getD_eq_getD_getElem?,lookup,h]

/-- Functional form. For repeated queries bind `indexed ys` once,
then pass its `lookup` function to local computations. -/
def cache (ys : IDs) : Weight := (indexed ys).lookup

theorem cache_eq (ys : IDs) : cache ys = positions ys := indexed_eq ys

end LinearMatroid.Two.Direct
