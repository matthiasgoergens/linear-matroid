import LinearMatroid.ChangeScan

/-! A cover for signed changes. A core label crosses a string of outside
labels, but at most two crossings can affect the signed vector. -/
namespace LinearMatroid.ChangeCover
open ChangeScan
variable {α : Type}

def bit (M : Rank α) (S : Mask α) (w : α) := M.r (add w S) - M.r S

def hits (M N : Rank α) (w : α) (S : Mask α) : List α → Nat
  | [] => 0
  | x :: xs => (if diff M N S x = diff M N (add w S) x then 0 else 1) +
      hits M N w (add x S) xs

theorem budget (M N : Rank α) (w : α) (S : Mask α) (xs : List α) :
    hits M N w S xs ≤ bit M S w + bit N S w := by
  induction xs generalizing S with
  | nil => simp [hits]
  | cons x xs ih =>
    specialize ih (add x S)
    have e := cancellation M N S x w
    have m := M.diminish w S (add x S) (fun _ h => .inr h)
    have n := N.diminish w S (add x S) (fun _ h => .inr h)
    have a := M.step w S
    have b := N.step w S
    have c := M.step w (add x S)
    have d := N.step w (add x S)
    rw [hits]
    split <;> unfold bit at * <;> unfold diff at * <;> omega

theorem two (M N : Rank α) (w : α) (S : Mask α) (xs : List α) :
    hits M N w S xs ≤ 2 := by
  have bound := budget M N w S xs
  have := M.step w S
  have := N.step w S
  unfold bit at bound
  omega

def score (a b j : Nat) : Int :=
  (if j < a then 1 else 0) - (if j < b then 1 else 0)

theorem jump (a b j : Nat) :
    score a b j - score a b (j+1) =
      (if a = j+1 then 1 else 0) - (if b = j+1 then 1 else 0) := by
  unfold score
  (repeat' split) <;> omega

theorem active (a b j : Nat) :
    score a b j ≠ score a b (j+1) ↔ a ≠ b ∧ (a = j+1 ∨ b = j+1) := by
  have h := jump a b j
  split at h <;> split at h <;> omega

/-- Starting late, the two internal thresholds account for the whole move. -/
theorem move (a b j r : Nat) (ha : a ≤ r) (hb : b ≤ r) (hj : j < r) :
    score a b j - score a b (r-1) =
      (if j < a ∧ a < r then 1 else 0) - (if j < b ∧ b < r then 1 else 0) := by
  unfold score
  (repeat' split) <;> omega

/-- The endpoint convention works equally for always spanned and never spanned. -/
theorem clip (l j r t : Nat) (lo : l ≤ j) (hi : j < r) :
    (j < max l (min r t)) ↔ j < t := by omega

def square (M N : Rank α) (S : Mask α) (x y : α) :=
  diff M N S x - diff M N (add y S) x

theorem third (M N : Rank α) (S : Mask α) (x y z : α) :
    square M N S x y - square M N (add z S) x y =
      square M N S x z - square M N (add y S) x z := by
  have eq : add y (add z S) = add z (add y S) := by
    funext a; simp [add,or_left_comm]
  unfold square
  rw [eq]
  omega

theorem triangle (M N : Rank α) (S : Mask α) (x y z : α)
    (turn : square M N S x y ≠ square M N (add z S) x y) :
    (square M N S x y ≠ 0 ∨ square M N (add z S) x y ≠ 0) ∧
    (square M N S x z ≠ 0 ∨ square M N (add y S) x z ≠ 0) ∧
    (square M N S y z ≠ 0 ∨ square M N (add x S) y z ≠ 0) := by
  have a := third M N S x y z
  have b := third M N S y x z
  have c : square M N S x y = square M N S y x := cancellation M N S x y
  have d : square M N (add z S) x y = square M N (add z S) y x :=
    cancellation M N _ x y
  omega

end LinearMatroid.ChangeCover
