import LinearMatroid.LinearRun

open LinearMatroid

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut tree : Two.Tree := .nil
  let mut prices : Array Int := #[]
  let mut live := 0
  let mut stack : List (Two.Tree × Nat) := []
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | [_, price] => prices := prices.push price.toInt!
    | ["open"] =>
      stack := (tree,live) :: stack
      tree := .nil
      live := 0
    | ["close"] =>
      let (s,k) :: tail := stack | throw (IO.userError "unmatched close")
      if live == 0 then
        IO.println "infeasible"
        return
      tree := .join s (.batch tree [] 0 1)
      live := k + (live-1)
      stack := tail
    | [label] =>
      tree := .batch tree [label.toNat!] 0 0
      live := live+1
    | _ => throw (IO.userError "bad row")
  unless stack.isEmpty do throw (IO.userError "unmatched open")
  let order : Comparison.Oracle := fun i j =>
    decide (prices[i]! > prices[j]! ∨ (prices[i]! = prices[j]! ∧ i ≥ j))
  let answer := Ram.Fast.solve (.batch tree [] live 0) order
  for i in answer.val.val do IO.println i
