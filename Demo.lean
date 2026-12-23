import LinearMatroid.TwoRun

open LinearMatroid LinearMatroid.Two LinearMatroid.TwoRun

-- Reject one minimum on the left, meld with the right, take both ends.
def exampleTree : Tree :=
  .batch (.join (.batch .nil [0,1] 1 0) (.batch .nil [2,3] 0 0)) [4] 1 1

def program := build exampleTree

def demo (weights : List Nat) :=
  run (ids exampleTree) program (fun i => weights[i]?.getD 0)

#eval (Decision.depth program.low, Decision.depth program.high)
#eval demo [9,1,7,3,8]
#eval demo [1,1,1,1,1]
#check correct exampleTree (by decide)
