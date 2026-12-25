import LinearMatroid.CutFollow
import LinearMatroid.HomeQuota
import LinearMatroid.PermCount

/-!
The explicit hard inputs of CUT_BARRIER.md for the nested matroid.

There are `2 ^ d` locations of `W = 6 * d * s` slots each, and labels
are `0, …, n - 1` with `n = 2 ^ d * W`.  Label `u` has home `u / W` and
offset `u % W`:

* offsets `[0, 4m)`: resident winners, which sit in their own slot;
* offsets `[4m, 5m)`: satellites, in `s` blocks of `d`;
* offsets `[5m, 6m)`: resident losers, which sit in their own slot.

An input `z` gives every block a list of `d` bits.  The satellite with
index `i` of block `k` of home `a` goes to the neighbour `nbr a b` of
`a` across the bit `b = z[a * s + k][i]`, to the slot with offset
`4m + k * d + b` there.  In a valid input the first `popcount a`
entries of a block are the set bits of `a` in some order and the rest
are the clear bits in some order, so who wins is public.
-/
namespace LinearMatroid.CutFamily

open CutFollow

variable (d s : Nat)

def m : Nat := d * s
def W : Nat := 6 * m d s
def L (d : Nat) : Nat := 2 ^ d
def n : Nat := L d * W d s

def home (u : Nat) : Nat := u / W d s
def off (u : Nat) : Nat := u % W d s

def isSat (u : Nat) : Bool := decide (4 * m d s ≤ off d s u ∧ off d s u < 5 * m d s)
def isRes (u : Nat) : Bool := !isSat d s u

/-- The set bits of `a`, pointing to lower neighbours. -/
def lowBits (d a : Nat) : List Nat := (List.range d).filter (fun b => decide (a / 2 ^ b % 2 = 1))

/-- The clear bits of `a`, pointing to higher neighbours. -/
def highBits (d a : Nat) : List Nat := (List.range d).filter (fun b => !decide (a / 2 ^ b % 2 = 1))

def nbr (a b : Nat) : Nat := if a / 2 ^ b % 2 = 1 then a - 2 ^ b else a + 2 ^ b

/-- The index of a satellite among those of its home. -/
def idx (u : Nat) : Nat := off d s u - 4 * m d s

/-- The bit along which the satellite `u` travels. -/
def bit (z : List (List Nat)) (u : Nat) : Nat :=
  (z.getD (home d s u * s + idx d s u / d) []).getD (idx d s u % d) 0

/-- The weight of a label: the slot it sits in. -/
def pos (z : List (List Nat)) (u : Nat) : Nat :=
  if isSat d s u then
    nbr (home d s u) (bit d s z u) * W d s + 4 * m d s + idx d s u / d * d + bit d s z u
  else u

def winner (u : Nat) : Bool :=
  decide (off d s u < 4 * m d s) ||
    (isSat d s u && decide (idx d s u % d < (lowBits d (home d s u)).length))

def E : List Nat := List.range (n d s)
def B : List Nat := (E d s).filter (winner d s)

def res (a : Nat) : List Nat :=
  (List.range (4 * m d s)).map (a * W d s + ·) ++
    (List.range (m d s)).map (a * W d s + 5 * m d s + ·)

/-- The public data: the nested matroid of `HomeQuota` and the residents. -/
def pub : Pub where
  r := HomeQuota.rank (home d s) (E d s) (B d s)
  res := res d s
  home := home d s
  isRes := isRes d s
  low := fun a => a * W d s
  high := fun a => a * W d s + (W d s - 1)

/-- `t` is a satellite with home `a`. -/
def Sat (t a : Nat) : Prop := isSat d s t = true ∧ home d s t = a

/-- The input `z` is valid. -/
def Ok (z : List (List Nat)) : Prop :=
  z.length = L d * s ∧ ∀ a < L d, ∀ k < s, ∃ pl ph,
    z.getD (a * s + k) [] = pl ++ ph ∧ pl.Perm (lowBits d a) ∧ ph.Perm (highBits d a)

end LinearMatroid.CutFamily
