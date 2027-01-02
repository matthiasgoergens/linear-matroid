import LinearMatroid.LocalLoad

/-! Two different distributions for a row probe. The posterior names
the pivot. Record capital pays for a large set whichever way it goes. -/
namespace LinearMatroid.PosteriorRows

/-- The low group gets a hit on each outcome when the high group
can fund its increase on no. Otherwise hit the high group and the
exact pivot on yes, using the low group's completed forecasts. -/
theorem split (l h : Rat) (lp : 0 ≤ l) (hp : 0 ≤ h) :
    (l + h ≤ l + h ∧ (3/2)*l ≤ l + h ∧ l/2 ≤ h) ∨
    ((2/3)*l + (3/2)*h ≤ l+h ∧ l ≤ l+h ∧ h < l/2) := by grind

/-- On a hidden input the high and exact-pivot records always say yes.
The posterior masses of the three groups need not resemble capital. -/
theorem progress (lo eq hi mass : Nat) (_sum : lo+eq+hi = mass)
    (left : 2*(lo+eq) ≥ mass) (right : 2*(eq+hi) ≥ mass) (rich : Bool) :
    mass ≤ 2 * (if rich then lo+eq else eq+hi) := by split <;> omega

/-- The true record starts with one unit. A charge costs either a
multiplication by 3/2 or the completion of a previously open row. -/
inductive Play : Rat → Nat → Nat → Prop where
  | start : Play 1 0 0
  | boost {w h s} : Play w h s → Play ((3/2)*w) (h+1) s
  | settle {w h s} : Play w h s → Play ((2/3)*w) (h+1) (s+1)
  | free {w h s} : Play w h s → Play w (h+1) (s+1)

theorem capital {w : Rat} {h s : Nat} (p : Play w h s) :
    0 ≤ w ∧ (3/2:Rat)^h ≤ w * (3/2:Rat)^(2*s) := by
  induction p with
  | start => simp; grind
  | boost _ ih => rw [Rat.pow_succ]; grind
  | @settle w h s _ ih =>
    rw [show 2*(s+1) = 2*s+1+1 by omega, Rat.pow_succ _ (2*s+1),
      Rat.pow_succ _ (2*s),Rat.pow_succ _ h]
    grind
  | @free w h s _ ih =>
    rw [show 2*(s+1) = 2*s+1+1 by omega, Rat.pow_succ _ (2*s+1),
      Rat.pow_succ _ (2*s),Rat.pow_succ _ h]
    have := Rat.mul_nonneg ih.1 (Rat.pow_nonneg (n:=2*s) (show (0:Rat) ≤ 3/2 by grind))
    grind

theorem scale (n s : Nat) :
    (2:Rat)^n * (3/2:Rat)^(2*s) ≤ (3/2:Rat)^(2*n + 2*s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+2*s = (2*n+2*s)+1+1 by omega,
      Rat.pow_succ _ (2*n+2*s+1), Rat.pow_succ _ (2*n+2*s),Rat.pow_succ _ n]
    have := Rat.pow_nonneg (n:=2*n+2*s) (show (0:Rat) ≤ 3/2 by grind)
    grind

theorem increasing {i j : Nat} (lt : i < j) :
    (3/2:Rat)^i < (3/2:Rat)^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := Rat.pow_pos (n:=j) (show (0:Rat) < 3/2 by grind)
    rw [Rat.pow_succ _ j]
    by_cases e : i = j
    · subst i; grind
    have := ih (by omega)
    grind

theorem path {w : Rat} {h s n m : Nat} (p : Play w h s)
    (bound : w ≤ (2:Rat)^n) (used : s ≤ m) : h ≤ 2*n + 2*m := by
  have c := (capital p).2
  have u := Rat.mul_le_mul_of_nonneg_right bound
    (Rat.pow_nonneg (n:=2*s) (show (0:Rat) ≤ 3/2 by grind))
  have le := scale n s
  by_cases g : 2*n+2*s < h
  · have := increasing g
    grind
  omega

/-- Uniform multiset prior. Indices count inputs, total queries and total hits. -/
inductive Tree (k : Nat) : Nat → Nat → Nat → Prop where
  | leaf (n : Nat) : Tree k n 0 0
  | ask {l r a b c d g : Nat} : Tree k l a b → Tree k r c d →
    l+r ≤ 2*k*g → Tree k (l+r) (a+c+(l+r)) (b+d+g)

theorem cost {k n q j : Nat} (t : Tree k n q j) : q ≤ 2*k*j := by
  induction t with
  | leaf => simp
  | ask _ _ _ ih ig => rw [Nat.mul_add,Nat.mul_add]; omega

open LocalLoad
variable {α β : Type}

theorem times (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem billing (rows : List α) (qs : List β) (c : α → Nat)
    (flip : α → β → Bool) (k : Nat)
    (small : ∀ i ∈ rows, k * qs.countP (flip i) ≤ qs.length) :
    k * total qs (bill flip rows c) ≤ qs.length * total rows c := by
  rw [double_count, ← times, ← times rows c]
  apply mono
  intro i hi
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (small i hi)

theorem offset (xs : List α) (f : α → Nat) (d : Nat) :
    total xs (fun x => d + f x) = xs.length*d + total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

/-- Sum over independent draws of the prediction p and the truth q.
The capacities can differ for every p in the very same leaf. -/
theorem leaf (rows : List α) (xs : List β) (c : β → α → Nat) (d : β → Nat)
    (flip : β → α → β → Bool) (loss : β → β → Nat) (k : Nat)
    (small : ∀ p ∈ xs, ∀ i ∈ rows, k * xs.countP (flip p i) ≤ xs.length)
    (cover : ∀ p ∈ xs, ∀ q ∈ xs, loss p q ≤ d p + bill (flip p) rows (c p) q) :
    k * total xs (fun p => total xs (loss p)) ≤
      xs.length * total xs (fun p => k*d p + total rows (c p)) := by
  rw [← times, ← times xs (fun p => k*d p + total rows (c p))]
  apply mono
  intro p hp
  have a := Nat.mul_le_mul_left k (mono xs (loss p) _ (cover p hp))
  rw [offset,Nat.mul_add,Nat.mul_left_comm k xs.length] at a
  rw [Nat.mul_add]
  exact Nat.le_trans a (Nat.add_le_add_left (billing rows xs (c p) (flip p) k (small p hp)) _)

end LinearMatroid.PosteriorRows
