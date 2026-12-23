import LinearMatroid.RamClassify
import LinearMatroid.RamCompatible

/-! Run with lake env lean -s 65536 RamDemo.lean. -/
open LinearMatroid

def priorities : Comparison.Oracle := fun i j => decide (i ≤ j)

def smallHeap : Two.Tree := .batch (.join (.batch .nil [0,1] 1 0)
    (.batch .nil [2,3] 0 1)) [4] 1 1

def classified := Ram.classify smallHeap priorities
#eval (classified.val,classified.steps)
#guard classified.val.live == [2]
#guard classified.val.rejected == [0,1]
#guard classified.val.accepted == [3,4]

def upper : List Family.Rule :=
  [⟨fun x => decide (x ≥ 2),1⟩,⟨fun _ => true,2⟩]
def chosen := Ram.basis [0,1,2,3] upper priorities
#eval (chosen.val.val,chosen.val.calls,chosen.steps)
#guard chosen.val.val == [1,3]

def shared : List TwoFamily.Rule :=
  [⟨fun x => decide (3 ≤ x),0,2⟩,
   ⟨fun x => decide (x ≠ 3 ∧ x ≠ 4),0,2⟩,
   ⟨fun x => decide (x ≠ 5),0,2⟩]
def team := Ram.dagMaximum [0,1,2,3,4,5] shared priorities
#eval (team.val.val,team.val.calls,team.steps)
#guard team.val.val.mergeSort == [2,4,5]

-- One more label than the base case. Compare both charges and results
-- with the original query-counting solver on a tied, reversed instance.
def recursive : Two.Tree := .batch .nil (List.range 4097) 150 3947
def tied : Comparison.Oracle := fun _ _ => true
#eval
  let a := Ram.solve recursive tied
  let b := Two.Direct.solve recursive tied
  (a.val.val == b.val && a.val.calls == b.calls,a.val.calls,a.val.val.length,a.steps)
