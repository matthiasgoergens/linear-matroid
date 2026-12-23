import LinearMatroid.TwoBasis

/-! Run with lake env lean -s 65536 DirectDemo.lean.
The larger example has two large children, a pending path and ties. -/
open LinearMatroid Two Two.Direct

def tiny : Tree :=
  .batch (.join (.batch .nil [0,1] 1 0) (.batch .nil [2,3] 0 0)) [4] 1 1

def keys (x : Nat) := [9,1,7,3,8][x]?.getD 0
#eval classify tiny (fun i j => decide (keys i ≤ keys j))

def side (start : Nat) : Tree :=
  .batch .nil (List.range' start 1024) 180 90

def forked : Tree :=
  .batch (.join (side 0) (side 1024)) (List.range' 2048 24) 700 832

def weights (x : Nat) := (173*x + 17) % 317
def directExample := solve forked (fun i j => decide (weights i ≤ weights j))
#eval (directExample.calls,directExample.val.length,directExample.val.take 10)

-- Both 4352-label children exceed the block size, forcing a fork.
def largeSide (start : Nat) : Tree :=
  .batch .nil (List.range' start 4352) 180 90

def largeFork : Tree :=
  .batch (.join (largeSide 0) (largeSide 4352)) (List.range' 8704 24) 3700 4488

def largeResult := solve largeFork (fun i j => decide (weights i ≤ weights j))
#eval (largeResult.calls,largeResult.val.length,largeResult.val.take 10)

-- Pick two labels. The first pair must contribute exactly one label.
def team : TwoExchange.Tree :=
  .join (.quota 1 1 (.join (.leaf 0) (.leaf 1))) (.join (.leaf 2) (.leaf 3))

#eval (quotas team 2 (fun i j => decide (keys i ≤ keys j))).val

-- The same constraints supplied as an unordered list of interval rules.
def rules : List TwoFamily.Rule :=
  [⟨fun _ => true,0,2⟩,⟨fun i => decide (i < 2),1,1⟩]

def chosen (w : Nat → Int) :=
  let xs := [0,1,2,3]
  let k := largest xs rules
  let result := flat xs rules k (fun i j => decide (w i ≤ w j))
  (result.calls,result.val)

#eval chosen (fun x => (keys x : Int) - 10)
#eval chosen (fun _ => -1)

-- Upper quotas only. Infer the rank and decode the returned mask.
def upperRules : List Family.Rule :=
  [⟨fun _ => true,2⟩,⟨fun i => decide (i < 2),1⟩]
def upperExample :=
  let xs := [0,1,2,3]
  let a := basis xs upperRules (fun i j => decide (keys i ≤ keys j))
  (a.calls,xs.filter a.val)
#eval upperExample
#guard upperExample.2 == [0,2]
