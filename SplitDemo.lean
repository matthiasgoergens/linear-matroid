import LinearMatroid.SplitCorrect

/-!
Runs the Lean implementation of the split-code algorithm on small binary
matroids. Not part of the library. Run with `lake env lean SplitDemo.lean`.
For every trial it reports whether the certificate check accepted the
program's own answer (so that no fallback was needed) and whether the
direct answer equals plain greedy. Fail on any disagreement with greedy,
the wrapper or the comparison log.
-/
open LinearMatroid.Runnable

def reduce (basis : List Nat) (v : Nat) : Nat :=
  basis.foldl (fun v b => min v (v ^^^ b)) v

def insertSorted (v : Nat) : List Nat → List Nat
  | [] => [v]
  | b :: t => if v > b then v :: b :: t else b :: insertSorted v t

def binaryRank (cols : Array Nat) (A : List Nat) : Nat :=
  (A.foldl (fun bs a =>
    let v := reduce bs (cols.getD a 0)
    if v = 0 then bs else insertSorted v bs) []).length

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def shuffle (n seed : Nat) : Array Nat :=
  let keyed := (List.range n).map (fun i => (lcg (lcg (seed + 7919 * i)) / 2 ^ 20, i))
  ((keyed.toArray.qsort (fun a b => a.1 < b.1)).map (·.2))

def greedySorted (r : List Nat → Nat) (sorted : List Nat) : List Nat :=
  (sorted.foldl (fun (acc : List Nat × List Nat) x =>
    if r acc.1 < r (x :: acc.1) then (x :: acc.1, x :: acc.2) else (x :: acc.1, acc.2))
    ([], [])).2

/-- `trials` random orders and samples of size `k`. -/
def batch (name : String) (cols : Array Nat) (k trials : Nat) : IO Unit := do
  let n := cols.size
  let E := List.range n
  let r := binaryRank cols
  let mut accepted := 0
  let mut agree := 0
  let mut total := 0
  for t in [0:trials] do
    let perm := shuffle n (1000 + 17 * t)
    let weight : Array Nat := Id.run do
      let mut wt := Array.replicate n 0
      for i in [0:n] do
        wt := wt.set! (perm.getD i 0) i
      return wt
    let lt := fun x y => decide (weight.getD x 0 < weight.getD y 0)
    let sample := ((shuffle n (5000 + 31 * t)).toList.take k)
    let strat := (splitProg r E sample).toStrat
    let out := exec lt strat [] 0
    let ok := E.all (fun x => checkOne r out.2.2.1 E out.1 (logWit out.2.2.1 E out.1) x)
    let ans := splitDirect r lt E sample
    let wrapped := splitSolve r lt (fun zs => zs.headD 0) E sample
    let want := greedySorted r perm.toList
    if ok then accepted := accepted + 1
    if ans.1.mergeSort = want.mergeSort then agree := agree + 1
    if ans.1.mergeSort != want.mergeSort || ans.1 != wrapped.1 || ans.2 != out.2.2.2 then
      throw (IO.userError s!"{name} trial {t} failed")
    total := total + ans.2
  IO.println s!"{name}: n={n} k={k} trials={trials} certificate_accepted={accepted} agrees_with_greedy={agree} mean_comparisons={total / trials}"

def k4 : Array Nat := #[3, 5, 9, 6, 10, 12]
def fano : Array Nat := #[1, 2, 3, 4, 5, 6, 7]
def sum9 : Array Nat := #[1, 2, 3, 8, 16, 24, 32, 64, 96]

#eval batch "K4" k4 2 40
#eval batch "K4" k4 4 40
#eval batch "Fano" fano 2 40
#eval batch "Fano" fano 5 40
#eval batch "direct sum" sum9 2 20
