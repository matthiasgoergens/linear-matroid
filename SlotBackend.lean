import LinearMatroid.LinearRun

/-! One prefix quota instance, rows "label price lower upper".
Label -1 means no arrival. The final quota fixes the total. -/
open LinearMatroid

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut tree : Two.Tree := .nil
  let mut prices : Array Int := #[]
  let mut accepted := 0
  let mut possible := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [label, price, low, high] := (line.trimAscii.toString.splitOn " ")
      | throw (IO.userError "bad row")
    let lo := low.toNat!
    let hi := high.toNat!
    let xs := if label == "-1" then [] else [label.toNat!]
    prices := prices.push price.toInt!
    possible := possible + xs.length
    if max accepted lo > min possible hi then
      IO.println "infeasible"
      return
    tree := .batch tree xs (possible-hi) (lo-accepted)
    accepted := max accepted lo
    possible := min possible hi
  unless possible == accepted do throw (IO.userError "unfixed size")
  let order : Comparison.Oracle := fun i j =>
    decide (prices[i]! > prices[j]! ∨ (prices[i]! = prices[j]! ∧ i ≥ j))
  let answer := Ram.Fast.solve tree order
  for i in answer.val.val do IO.println i
