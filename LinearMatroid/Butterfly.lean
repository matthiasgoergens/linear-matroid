import Std

/-! Switch routings in BUTTERFLY.md. Wires are words indexed by bit.
A step may change only the bit indexed by its layer. -/
namespace LinearMatroid.Butterfly

abbrev Wire := Nat → Bool

def legal (w : Nat → Wire) (a b : Nat) :=
  ∀ i, a ≤ i → i < b → ∀ j, j ≠ i → w i j = w (i+1) j

theorem frozen (w : Nat → Wire) (a b j : Nat) (h : legal w a b)
    (le : a ≤ b) (out : j < a ∨ b ≤ j) : w a j = w b j := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a; rfl
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    have hh : legal w a b := fun i l u => h i l (by omega)
    exact (ih hh (by omega) (by omega)).trans (h b (by omega) (by omega) j (by omega))

/-- The endpoints fix the wire at every intermediate layer. -/
theorem route (w : Nat → Wire) (a b i : Nat) (h : legal w a b)
    (l : a ≤ i) (u : i ≤ b) :
    w i = fun j => if a ≤ j ∧ j < i then w b j else w a j := by
  funext j
  split
  · exact frozen w i b j (fun k d => h k (by omega)) u (by omega)
  · exact (frozen w a i j (fun k d v => h k d (by omega)) l (by omega)).symm

/-- For distinct paths the sum of the switch loads counts each path
once per stage. A switch has only two inputs. -/
theorem settings (loads : List Nat) (s t : Nat)
    (cap : ∀ x ∈ loads, x ≤ 2) (count : loads.sum = s*t) :
    s*t ≤ 2*loads.length := by
  rw [← count]
  clear count
  induction loads with
  | nil => simp
  | cons x xs ih =>
    have := cap x (by simp)
    have := ih (fun y hy => cap y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.mul_add]
    omega

def err (p a : Bool) : Nat := if p = a then 0 else 1

/-- One expected wrong bit per unqueried independent pair, allowing
the predicted set to contain both labels or neither. -/
theorem unseen (p q : Bool) :
    err p true + err q false + (err p false + err q true) = 2 := by
  cases p <;> cases q <;> decide

/-- After clearing denominators the exponent st/8 pays for
the choice of a leaf and leaves 7n/2048 bits to spare. -/
theorem exponent (n t k s : Nat) (vol : n ≤ 16*t*k) (half : k = 2*s) :
    8*n ≤ 256*(s*t) := by
  rw [half, Nat.mul_assoc 16, Nat.mul_comm t, Nat.mul_assoc 2, ← Nat.mul_assoc] at vol
  omega

end LinearMatroid.Butterfly
