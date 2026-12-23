import LinearMatroid.LinearRun

/-! Run with lake env lean -s 65536 LinearDemo.lean. -/
open LinearMatroid

def priorities : Comparison.Oracle := fun i j => decide (i ≤ j)
def smallHeap : Two.Tree := .batch (.join (.batch .nil [0,1] 1 0)
    (.batch .nil [2,3] 0 1)) [4] 1 1
def classified := Ram.Fast.classify smallHeap priorities
#guard classified.val.live == [2]
#guard classified.val.rejected == [0,1]
#guard classified.val.accepted == [3,4]

def team : TwoExchange.Tree :=
  .quota 2 3 (.join (.quota 1 2 (.join (.leaf 0) (.leaf 1)))
    (.quota 0 1 (.join (.leaf 2) (.leaf 3))))
#guard (Ram.Fast.quotas team 2 priorities).val.val == [1,3]
#guard (Ram.Fast.maximum team priorities).val.val == [0,1,3]

def padding : Nat → Two.Tree → Two.Tree
  | 0, t => t
  | n+1, t => .batch (padding n t) [] 0 0

def checkHeap (s : Two.Tree) (le : Comparison.Oracle) (expected : Offline.IDs) : IO Unit := do
  let a := Ram.Fast.solve s le
  unless a.val.val == expected do throw (IO.userError "unexpected labels")
  IO.println (a.val.calls, a.val.val.length, a.steps)

-- Ties and reversed orientation, with a long empty path.
#eval checkHeap (.batch (padding 2048 .nil) (List.range 4097) 150 3947)
  (fun _ _ => true) (List.range' 150 3947)

-- Two large children force the branching case of the batching walk.
#eval checkHeap (.batch (.join (.batch .nil (List.range 4097) 0 0)
  (.batch .nil (List.range' 4097 4097) 0 0)) [] 5000 3194)
  priorities (List.range' 5000 3194)
