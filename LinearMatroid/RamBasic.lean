import LinearMatroid.TwoMass

/-! Unit-cost RAM with persistent constructor cells. Registers contain
words (including labels, counters and addresses). Reading or writing a
field, allocation, arithmetic, comparison and control transfer each
cost a unit. A straight-line block may pad its charge. Use let bindings
to share subresults. The step counter itself is ghost state. -/
namespace LinearMatroid.Ram
open Offline

structure Run (α : Type) where
  val : α
  steps : Nat
  deriving Repr

def append (ys zs : IDs) : Run IDs :=
  match ys with
  | [] => ⟨zs,4⟩
  | y::rest =>
    let a := append rest zs
    ⟨y::a.val,a.steps + 20⟩

@[simp] theorem append_val (xs ys : IDs) : (append xs ys).val = xs ++ ys := by
  induction xs <;> simp_all [append]

theorem append_steps (xs ys : IDs) : (append xs ys).steps ≤ 20*(xs.length+1) := by
  induction xs <;> simp only [append,List.length_cons,List.length_nil] <;> omega

end LinearMatroid.Ram
