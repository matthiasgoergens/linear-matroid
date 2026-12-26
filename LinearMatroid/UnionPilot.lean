import LinearMatroid.Cover

/-! Thinning the colours in a matroid union. See UNION_PILOT.md. -/
namespace LinearMatroid.UnionPilot

/-- Replacing one independent sample by one common coin only
reduces the expected value of a submodular test. Integer weights
for retain and skip, with no division. -/
def tree (a b : Nat) (f : List Nat → Nat) : List Nat → Nat
  | [] => f []
  | x::t => b * tree a b f t + a * tree a b (fun s => f (x::s)) t

theorem bound (a b : Nat) (f g : List Nat → Nat) (u v : Nat) (xs : List Nat)
    (h : ∀ s, s.Sublist xs → f s + u ≤ g s + v) :
    tree a b f xs + (a+b)^xs.length * u ≤
    tree a b g xs + (a+b)^xs.length * v := by
  induction xs generalizing f g with
  | nil => simpa [tree] using h [] .slnil
  | cons x t ih =>
    have l := Nat.mul_le_mul_left b (ih f g (fun s hs => h s (.cons x hs)))
    have r := Nat.mul_le_mul_left a (ih (fun s => f (x::s)) (fun s => g (x::s))
      (fun s hs => h _ (.cons_cons x hs)))
    simp only [tree,List.length_cons,Nat.pow_succ,Nat.add_mul,Nat.mul_add,
      Nat.mul_left_comm,Nat.mul_comm] at l r ⊢
    omega

def DR (f : List Nat → Nat) :=
  ∀ x t s, List.Sublist s t → f (x::t) + f s ≤ f (x::s) + f t

theorem couple (a b : Nat) (f : List Nat → Nat) (dr : DR f) (xs : List Nat) :
    (a+b)^xs.length * (b * f [] + a * f xs) ≤ (a+b) * tree a b f xs := by
  induction xs with
  | nil => simp [tree,Nat.add_mul,Nat.add_comm]
  | cons x t ih =>
    have e := bound a b f (fun s => f (x::s)) (f (x::t)) (f t) t
      (fun s hs => by simpa [Nat.add_comm] using dr x t s hs)
    have k := Nat.mul_le_mul_left a e
    suffices (a+b)^t.length * (b * f [] + a * f (x::t)) ≤
        b * tree a b f t + a * tree a b (fun s => f (x::s)) t by
      rw [tree,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (a+b),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ this
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at ih k ⊢
    omega

/-- Swapping an old winner to the right across a loser cannot
increase the number of selected winners. -/
theorem delay {α : Type} (M : Rank α) (W : Mask α) (x y : α) :
    M.r (add x (add y W)) + M.r W ≤ M.r (add x W) + M.r (add y W) :=
  M.diminish x W (add y W) (fun _ e => Or.inr e)

/-- The capped colour budget simultaneously bounds losses and gains.
The final layer has no losers, so only earlier layers pay for gains. -/
theorem errors (sample tail capacity closedWins tailWins gains lost
    firstBudget lastBudget : Nat)
    (won : firstBudget ≤ closedWins) (last : lastBudget ≤ tailWins)
    (sat : closedWins + gains ≤ capacity)
    (counts : lost + closedWins + tailWins = sample + tail) :
    lost + firstBudget + lastBudget ≤ sample + tail ∧
    gains + firstBudget ≤ capacity := by omega

end LinearMatroid.UnionPilot
