import Std

/-! Exhaust the possible first seeds on seven labels. Labels in p
order are e,f,g,b,c,a,d. Three bits per rank, indexed by subset. -/
namespace LinearMatroid.NestedScans

def table : Nat :=
  22515432074946965214995923808291485397864322865136427914342294966663045021532147556261034616084894571684162368509000
def r (m : Nat) := (table >>> (3*m)) &&& 7
def labels := List.range 7
def masks := List.range 128
def bit (i : Nat) := 1 <<< i
def wins (m i : Nat) : Bool := decide (r m < r (m ||| bit i))
def ideal (m : Nat) : Bool := !m.testBit 4 || m.testBit 3

def check (m : Nat) : Bool :=
  labels.all fun i =>
    let u := m ||| bit i
    r m ≤ r u && r u ≤ r m + 1 &&
    labels.all fun j =>
      let v := m ||| bit j
      decide (r (u ||| v) + r m ≤ r u + r v)

set_option maxHeartbeats 4000000 in
theorem matroid : r 0 = 0 ∧ masks.all check = true := by decide +kernel

def targets := [3,5,6]
def strongSeeds := masks.filter fun m => ideal m && r (m ||| 104) == r m + 3

/-- Strict A predecessors for e,f,g,b,c,a,d. -/
def pred : Nat → Nat
  | 0 => 104
  | 1 => 96
  | 2 => 56
  | 4 => 8
  | _ => 0

def trigger (p : List Nat) (m y : Nat) : Nat :=
  match p with
  | [] => 7
  | x :: xs => if wins (m ||| bit x) y then trigger xs (m ||| bit x) y else x

def run (p : List Nat) (m y : Nat) : Bool :=
  ideal m && wins m y && (pred (trigger p m y)).testBit y

theorem second : labels.filter (fun i => wins (bit i - 1) i) = [0,1,2,4] := by
  decide +kernel

theorem obstruction : strongSeeds = [0,4] ∧ strongSeeds.all (fun m =>
    targets.all (fun y => !run labels m y)) = true := by decide +kernel

def reordered := [1,0,2,3,4,5,6]

theorem repair : run reordered 0 3 = true ∧ run reordered 24 5 = true ∧
    run reordered 56 6 = true ∧ trigger reordered 0 3 = 0 ∧
    trigger reordered 24 5 = 2 ∧ trigger reordered 56 6 = 1 := by decide +kernel

end LinearMatroid.NestedScans
