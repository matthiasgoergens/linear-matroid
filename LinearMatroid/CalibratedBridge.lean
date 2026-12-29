import LinearMatroid.Ports

/-! Local rank identities for CALIBRATED_BRIDGE.md.
q,l are the ranks before the last bin with the first slot off/on.
z counts final-bin labels, s counts designated pair labels. -/
namespace LinearMatroid.CalibratedBridge

def base (m q l z : Nat) := (min (m-1) (q+z), min m (l+z))

def enlarged (m q l z s : Nat) :=
  (min m (q + min 1 s + z),
   min (m+1) ((if 2 ≤ s then q+2 else l+s) + z))

/-- Saturation of slot one persists as later bins arrive. -/
theorem persist (i q c : Nat) :
    min (i+1) (q+1+c) = min i (q+c) + 1 := by omega

/-- At every supported synthetic prefix, the extra bit is a private
rank-one summand and the parent sees the identical port state. -/
theorem synthetic (m q l z s : Nat) (hm : 2 ≤ m)
    (cap : q < m ∧ l ≤ m)
    (before : s = 0 → z = 0) (after : s ≠ 0 → l = q+1) :
    let a := enlarged m q l z s
    let b := base m q l z
    a.1 = b.1 + min 1 s ∧ a.2 = b.2 + min 1 s ∧
      a.2 - a.1 = b.2 - b.1 := by
  simp only [enlarged,base]
  split <;> omega

/-- Real scan H starts with y, then x, then m-1 early labels
one per bin. Real scan J starts with m-2 early labels and both
late labels, then x. The ranks jump only upstairs at x. -/
theorem branches (m : Nat) (hm : 3 ≤ m) :
    enlarged m 0 0 0 1 = (1,1) ∧
    enlarged m 0 0 0 2 = (1,2) ∧
    enlarged m (m-1) (m-1) 0 2 = (m,m+1) ∧
    enlarged m (m-2) (m-2) 2 0 = (m,m) ∧
    enlarged m (m-2) (m-2) 2 1 = (m,m+1) := by
  simp only [enlarged,Prod.mk.injEq]
  (repeat' split) <;> omega

/-- A competitor agreeing with the original port count can be
built from a repaired ordinary staircase on the first m-2 bins. -/
theorem competitor (m a : Nat) (hm : 3 ≤ m) (ha : a ≤ 1) :
    base m (m-2+a) (m-2+a) 1 = (m-1,m-1+a) := by
  simp only [base,Prod.mk.injEq]
  omega

/-- Unnormalised positive deviations of a fair coin count from 32. -/
def deviations : Nat → Nat → Nat
  | 0, k => k - 32
  | n+1, k => deviations n k + deviations n (k+1)

-- Compute by Pascal rows to avoid exponential evaluation.
def row (n : Nat) := (List.range (65-n)).map (fun k => deviations n k)
def next (l : List Nat) := List.zipWith Nat.add l l.tail

theorem iterate (n : Nat) (h : n ≤ 64) :
    Nat.repeat next n ((List.range 65).map (fun k => k-32)) = row n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat, ih (by omega)]
    apply List.ext_getElem
    · simp [next,row]; omega
    · intro i hi hj
      simp [next,row] at hi hj
      simp [next,row,deviations]

theorem binomial : 3 * 2^63 ≤ deviations 64 0 := by
  have a := iterate 64 (by decide)
  have b : Nat.repeat next 64 ((List.range 65).map (fun k => k-32)) =
      [29321986255081448544] := by decide +kernel
  rw [a] at b
  change [deviations 64 0] = [_] at b
  have := List.cons.inj b
  omega

/-- For each block the mean prefix slack is one. At most 1/4
of a label in expectation is immediately below the price cutoff. -/
theorem cost (excess missed near gap : Rat)
    (bin : 3/2 ≤ excess) (cap : excess ≤ missed + 1)
    (band : near ≤ 1/4) (away : missed - near ≤ 256*gap) :
    1/1024 ≤ gap := by grind

theorem spread (loss changes : Rat)
    (lower : 2^40 / 32768 ≤ loss)
    (repair : changes ≤ 4 * 2^20 + 3)
    (optimal : loss ≤ 3 * changes) : False := by
  have a : (2:Rat)^40 / 32768 = 33554432 := by decide +kernel
  have b : 4 * (2:Rat)^20 + 3 = 4194307 := by decide +kernel
  rw [a] at lower
  rw [b] at repair
  grind

end LinearMatroid.CalibratedBridge
