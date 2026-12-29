import LinearMatroid.StopGame

/-! Unnormalised discounted success for an interleaved product of games.
A state already includes its local mass. An action splits one coordinate.
The stopping reward is the largest mass of a single answer. -/
namespace LinearMatroid.ShuffleGame

variable {S : Type}

def prod (f : S → Rat) : List S → Rat
  | [] => 1
  | x :: xs => f x * prod f xs

theorem append (f : S → Rat) (xs ys : List S) :
    prod f (xs ++ ys) = prod f xs * prod f ys := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => simp only [List.cons_append, prod, ih, Rat.mul_assoc]

theorem mono {f g : S → Rat} (hf : ∀ s, 0 ≤ f s) (h : ∀ s, f s ≤ g s)
    (xs : List S) : 0 ≤ prod f xs ∧ prod f xs ≤ prod g xs := by
  induction xs with
  | nil => simp [prod] <;> decide
  | cons x xs ih =>
    simp only [prod]
    exact ⟨Rat.mul_nonneg (hf x) ih.1,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h x) ih.1)
        (Rat.mul_le_mul_of_nonneg_left ih.2 (Rat.le_trans (hf x) (h x)))⟩

variable (reward : S → Rat) (split : S → S → S → Prop) (q : Rat)

inductive Earns : List S → Rat → Prop
  | stop (xs) : Earns xs (prod reward xs)
  | ask (l r : List S) {x y z : S} {a b : Rat} :
      split x y z → Earns (l ++ y :: r) a → Earns (l ++ z :: r) b →
      Earns (l ++ x :: r) (q * (a + b))

theorem tensor (V : S → Rat) (hr : ∀ s, 0 ≤ reward s)
    (hv : ∀ s, reward s ≤ V s) (hq : 0 ≤ q)
    (step : ∀ x y z, split x y z → q * (V y + V z) ≤ V x)
    {xs : List S} {v : Rat} (tree : Earns reward split q xs v) :
    v ≤ prod V xs := by
  have nn (s : S) := Rat.le_trans (hr s) (hv s)
  have pos (l : List S) := (mono nn (fun _ => Rat.le_refl) l).1
  induction tree with
  | stop xs => exact (mono hr hv xs).2
  | @ask l r x y z a b h _ _ ha hb =>
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (show a + b ≤ prod V (l ++ y :: r) + prod V (l ++ z :: r) by grind) hq)
    simp only [append, prod]
    have bound := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (step x y z h) (pos r)) (pos l)
    rw [← Rat.mul_add, ← Rat.add_mul, ← Rat.mul_assoc q, Rat.mul_comm q (prod V l), Rat.mul_assoc, ← Rat.mul_assoc q]
    exact bound

end LinearMatroid.ShuffleGame
