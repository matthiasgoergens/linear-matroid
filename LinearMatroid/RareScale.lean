import LinearMatroid.Posterior

/-! A staircase order at one of many dyadic scales.
The reference transcript follows the ordinary increasing order. -/
namespace LinearMatroid.RareScale

/-- Take both labels in each of the last L cells. -/
theorem fits (L i : Nat) (h : i ≤ 2*L) :
    2*(i-L) ≤ i ∧ 2*(2*L-L) = 2*L := by omega

/-- A comparison crossing a midpoint has distance below the period,
and that midpoint is in a half-open interval of the given distance. -/
theorem window (l i j L : Nat) (a : l ≤ i) (b : i < l+L)
    (c : l+L ≤ j) (e : j < l+2*L) :
    j-i < 2*L ∧ i < l+L ∧ l+L ≤ i+(j-i) := by omega

/-- Counting sorted grid points in (i,i+gap]. -/
theorem grid (i gap step : Nat) (h : 0 < step) (pts : List Nat)
    (lo : ∀ x ∈ pts, i < x) (hi : ∀ x ∈ pts, x ≤ i+gap)
    (spaced : pts.Pairwise (fun x y => x + step ≤ y)) :
    pts.length * step ≤ gap + step := by
  induction pts generalizing i gap with
  | nil => simp
  | cons x t ih =>
    have a := lo x (by simp)
    have b := hi x (by simp)
    rw [List.pairwise_cons] at spaced
    have low (y) (hy : y ∈ t) : x+step-1 < y := by
      have := spaced.1 y hy
      omega
    have high (y) (hy : y ∈ t) :
        y ≤ x+step-1 + (i+gap+1-(x+step)) := by
      have := hi y (by simp [hy])
      omega
    have := ih _ _ low high spaced.2
    cases t with
    | nil => simp
    | cons y u =>
      have := spaced.1 y (by simp)
      have := hi y (by simp)
      rw [List.length_cons,Nat.succ_mul]
      omega

/-- From the smallest possible period d*s onward, the spacing doubles.
One rounding unit per scale plus a geometric sum. -/
def Budget (gap : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | s, n::ns => n*s ≤ gap+s ∧ Budget gap (2*s) ns

theorem series (gap : Nat) (counts : List Nat) (s : Nat)
    (h : Budget gap s counts) :
    counts.sum*s ≤ counts.length*s + 2*gap := by
  induction counts generalizing s with
  | nil => simp
  | cons n ns ih =>
    rw [Budget] at h
    have a := ih _ h.2
    rw [Nat.mul_left_comm ns.sum 2, Nat.mul_left_comm ns.length 2] at a
    have b := h.1
    rw [List.sum_cons,List.length_cons,Nat.add_mul,Nat.succ_mul]
    omega

theorem rare (gap d s : Nat) (counts : List Nat)
    (h : Budget gap s counts) (scales : counts.length ≤ d)
    (ok : gap < d*s) : counts.sum ≤ 3*d := by
  have a := series gap counts s h
  have b := Nat.mul_le_mul_right s scales
  by_cases bad : counts.sum ≤ 3*d
  · exact bad
  have c := Nat.mul_le_mul_right s (show 3*d ≤ counts.sum by omega)
  rw [Nat.mul_assoc] at c
  omega

/-- At most b previously undiverted worlds first diverge at each
comparison. Twice b times the sum of their departure depths dominates
the square of their count. -/
def departures (b : Nat) (xs : List Nat) := ∀ x ∈ xs, x ≤ b

def work : List Nat → Nat
  | [] => 0
  | x::xs => x + xs.sum + work xs

theorem charge (b : Nat) (xs : List Nat) (h : departures b xs) :
    xs.sum * xs.sum ≤ 2*b*work xs := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    have a := h x (by simp)
    have l := Nat.mul_le_mul_right x a
    have r := Nat.mul_le_mul_right t.sum a
    have z := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons, work]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at *
    rw [Nat.mul_comm t.sum x]
    omega

end LinearMatroid.RareScale

namespace LinearMatroid.RareScale

theorem total (b rest : Nat) (xs : List Nat) (h : departures b xs) :
    xs.sum * (xs.sum + rest) ≤ 2*b*(work xs + xs.length*rest) := by
  have sq := charge b xs h
  have cap : xs.sum ≤ b * xs.length := by
    clear sq
    induction xs with
    | nil => simp
    | cons x t ih =>
      have := ih (fun y hy => h y (by simp [hy]))
      have := h x (by simp)
      rw [List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have pay := Nat.mul_le_mul_right rest cap
  rw [Nat.mul_assoc] at pay
  rw [Nat.mul_add, Nat.mul_add (2*b), Nat.mul_assoc 2 b (xs.length*rest)]
  omega

/-- At top scale the first quarter following position i remains
on the losing side for at least three quarters of the hit offsets. -/
theorem near (L p h : Nat) (early : 4*p < 3*L) (nearby : 4*h ≤ L) :
    p+h < L := by omega

theorem shift (q : Rat) (bound : q ≤ 1/4) :
    1/16 ≤ (q-1/2)*(q-1/2) := by
  have a := Rat.mul_le_mul_of_nonneg_left
    (show 1/4 ≤ 1/2-q by grind) (show 0 ≤ 1/2-q by grind)
  grind

end LinearMatroid.RareScale

namespace LinearMatroid.RareScale
open Posterior

/-- One coordinate of the distance to ANY proposed basis. -/
theorem distance (p b : Rat) (bit : b = 0 ∨ b = 1)
    (lo : 0 ≤ p) (hi : p ≤ 1) :
    2*(1/192)*var p - (1/192)*(1/192) ≤ (b-p)*(b-p) := by
  have v : var p ≤ p ∧ var p ≤ 1-p := by
    have := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ 1-p by grind)
    have := Rat.mul_le_mul_of_nonneg_left (show 1-p ≤ 1 by grind) lo
    unfold var
    grind
  rcases bit with h|h
  · have e := score 0 p (1/192)
    have le := Rat.mul_le_mul_of_nonneg_left v.1 (show (0 : Rat) ≤ 2*(1/192) by grind)
    exact Rat.le_trans (show _ ≤ 2*(1/192:Rat)*(p-0) - (1/192)*(1/192) by grind) (by grind)
  · have e := score p 1 (1/192)
    have le := Rat.mul_le_mul_of_nonneg_left v.2 (show (0 : Rat) ≤ 2*(1/192) by grind)
    exact Rat.le_trans (show _ ≤ 2*(1/192:Rat)*(1-p) - (1/192)*(1/192) by grind) (by grind)

/-- If a comparison is forced one way for a and the opposite way for b,
eliminating the inconsistent candidate preserves the true answer. -/
theorem duel {α : Type} (correct : α → Prop) (a b : α) (tail : List α)
    (ans : Bool) (ca : correct a → ans = true) (cb : correct b → ans = false)
    (someRight : ∃ x ∈ a::b::tail, correct x) :
    ∃ x ∈ (if ans then a else b)::tail, correct x := by
  cases ans <;> simp at * <;> grind

end LinearMatroid.RareScale
