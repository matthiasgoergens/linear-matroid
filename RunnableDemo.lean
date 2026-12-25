import LinearMatroid.Certified

/-!
Runs the verified solver on binary matroids and prints comparison counts.
Not part of the library. Run with `lake env lean RunnableDemo.lean`.
The binary rank below is not proved to satisfy `Lawful`; every answer is
therefore compared with plain greedy on the sorted order.
-/
open LinearMatroid.Runnable

/-- Basis kept in decreasing order with distinct leading bits. -/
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

/-- A pseudo-random permutation of `0 .. n-1` by sorting on hashed keys. -/
def shuffle (n seed : Nat) : Array Nat :=
  let keyed := (List.range n).map (fun i => (lcg (lcg (seed + 7919 * i)) / 2 ^ 20, i))
  ((keyed.toArray.qsort (fun a b => a.1 < b.1)).map (·.2))

/-- Position `2i` is the unit vector `e_i`, position `2i+1` a random
combination of `e_0 .. e_i` containing `e_i`. In position order the even
positions win and the odd ones lose, and every prefix of `2i` elements
has rank `i`. -/
def stairCols (t seed : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut s := seed
  for i in [0:t] do
    out := out.push (2 ^ i)
    s := lcg s
    out := out.push (2 ^ i + (s / 2 ^ 16) % 2 ^ i)
  return out

/-- Uniformly random columns of length `rk`. -/
def denseCols (n rk seed : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut s := seed
  for _ in [0:n] do
    s := lcg s
    out := out.push ((s / 2 ^ 8) % 2 ^ rk)
  return out

def greedySorted (r : List Nat → Nat) (sorted : List Nat) : List Nat :=
  (sorted.foldl (fun (acc : List Nat × List Nat) x =>
    if r acc.1 < r (x :: acc.1) then (x :: acc.1, x :: acc.2) else (x :: acc.1, acc.2))
    ([], [])).2

def log2ceil (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- Labels are positions scrambled by `perm`; label `perm[i]` has weight `i`. -/
def trial (name : String) (cols : Array Nat) (seed : Nat) : IO Unit := do
  let n := cols.size
  let perm := shuffle n seed
  let weight : Array Nat := Id.run do
    let mut wt := Array.replicate n 0
    for i in [0:n] do
      wt := wt.set! (perm.getD i 0) i
    return wt
  let labelCols : Array Nat := Id.run do
    let mut c := Array.replicate n 0
    for i in [0:n] do
      c := c.set! (perm.getD i 0) (cols.getD i 0)
    return c
  let r := binaryRank labelCols
  let lt := fun x y => decide (weight.getD x 0 < weight.getD y 0)
  let pickMid := fun (zs : List Nat) => zs.getD (zs.length / 2) 0
  let out := run r lt pickMid (List.range n)
  let want := greedySorted r perm.toList
  let same := decide (out.1.mergeSort = want.mergeSort)
  IO.println s!"{name}: n={n} winners={out.1.length} comparisons={out.2} n*ceil(log2 n)={n * log2ceil n} agrees_with_greedy={same}"

def askAll : List (Nat × Nat) → Strat → Strat
  | [], k => k
  | (a, b) :: t, k => .ask a b (fun _ => askAll t k)

/-- Guess a basis `B` and confirm it by comparing every outsider with
its fundamental circuit. This is the naive certificate: its cost is the
number of edges of the exchange graph at `B`. -/
def confirm (r : List Nat → Nat) (E B : List Nat) : Strat :=
  let out := E.filter (fun x => !B.contains x)
  let circuit := fun x => B.filter (fun b => r (x :: B.filter (· != b)) == r B)
  let cocircuit := fun b => out.filter (fun x => (circuit x).contains b)
  let pairs := out.flatMap (fun x => (circuit x).map (fun b => (b, x)))
  askAll pairs (.done (fun x => B.contains x)
    (fun x => if B.contains x then cocircuit x else circuit x))

/-- The guess is the greedy basis of a guessed order, which is the true
order with `swaps` adjacent transpositions applied. -/
def guessTrial (name : String) (cols : Array Nat) (seed swaps : Nat) : IO Unit := do
  let n := cols.size
  let perm := shuffle n seed
  let weight : Array Nat := Id.run do
    let mut wt := Array.replicate n 0
    for i in [0:n] do
      wt := wt.set! (perm.getD i 0) i
    return wt
  let labelCols : Array Nat := Id.run do
    let mut c := Array.replicate n 0
    for i in [0:n] do
      c := c.set! (perm.getD i 0) (cols.getD i 0)
    return c
  let r := binaryRank labelCols
  let lt := fun x y => decide (weight.getD x 0 < weight.getD y 0)
  let pickMid := fun (zs : List Nat) => zs.getD (zs.length / 2) 0
  let guessed : Array Nat := Id.run do
    let mut g := perm
    let mut s := seed + 99
    for _ in [0:swaps] do
      s := lcg s
      let i := (s / 2 ^ 16) % (n - 1)
      let a := g.getD i 0
      g := g.set! i (g.getD (i + 1) 0)
      g := g.set! (i + 1) a
    return g
  let B := greedySorted r guessed.toList
  let out := certified r lt pickMid (List.range n) (confirm r (List.range n) B)
  let want := greedySorted r perm.toList
  let same := decide (out.1.mergeSort = want.mergeSort)
  let right := decide (B.mergeSort = want.mergeSort)
  IO.println s!"{name}: n={n} swaps={swaps} guess_right={right} comparisons={out.2} agrees_with_greedy={same}"

#eval guessTrial "confirm staircase" (stairCols 32 1) 11 0
#eval guessTrial "confirm staircase" (stairCols 32 1) 11 8
#eval guessTrial "confirm dense" (denseCols 64 32 3) 5 0
#eval guessTrial "confirm dense" (denseCols 64 32 3) 5 8

#eval trial "staircase" (stairCols 16 1) 11
#eval trial "staircase" (stairCols 32 1) 11
#eval trial "staircase" (stairCols 64 1) 11
#eval trial "dense rank n/2" (denseCols 32 16 3) 5
#eval trial "dense rank n/2" (denseCols 64 32 3) 5
#eval trial "dense rank n/2" (denseCols 128 64 3) 5
