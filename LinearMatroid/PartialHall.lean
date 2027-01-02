import Std

/-! An eight-element rank table. Bit i names label i. -/
namespace LinearMatroid.PartialHall

def table : Nat :=
  887153195600405105799416770267101763926279285350991992911014722896338768669108221386209583414446313298735569431738690751778277138383328503001780351638763838421406744422035186985811475216280104808199291695333139788496582565790553160

def r (m : Nat) := (table >>> (3*m)) &&& 7

def labels := List.range 8

def rankCheck (m : Nat) : Bool :=
  labels.all fun i =>
    let u := m ||| (1 <<< i)
    r m ≤ r u && r u ≤ r m + 1 &&
    labels.all fun j =>
      let v := m ||| (1 <<< j)
      decide (r (u ||| v) + r m ≤ r u + r v)

set_option maxHeartbeats 4000000 in
theorem matroid : r 0 = 0 ∧ (List.range 256).all rankCheck = true := by decide +kernel

/-- P is 0 < 1, 2 < 3, 4 < 5 < 6. -/
def ideal (m : Nat) : Bool :=
  (!m.testBit 1 || m.testBit 0) && (!m.testBit 3 || m.testBit 2) &&
  (!m.testBit 5 || m.testBit 4) && (!m.testBit 6 || m.testBit 5)

def square (m y x : Nat) : Bool :=
  let u := m ||| (1 <<< y)
  let v := m ||| (1 <<< x)
  ideal m && ideal u && ideal v && !m.testBit y && !m.testBit x &&
    decide (r m + r (u ||| v) < r u + r v)

def possible (y x : Nat) := (List.range 256).any fun m => square m y x

/-- Strict successors in the partial certificate, for the two target labels. -/
def above (y : Nat) : Nat := if y == 4 then 99 else 15

def wins (m y : Nat) : Bool := decide (r m < r (m ||| (1 <<< y)))

def second := labels.filter fun x => wins ((1 <<< x)-1) x

def partners (y : Nat) :=
  second.filter fun x => x < y && (above y).testBit x && possible y x

theorem first : [4,7].all (fun y => (List.range 256).all fun m =>
    m.testBit y || (m &&& above y) != 0 || wins m y) = true := by decide +kernel

theorem obstruction : second = [0,1,3,6] ∧ partners 4 = [0] ∧ partners 7 = [0] := by
  decide +kernel

end LinearMatroid.PartialHall
