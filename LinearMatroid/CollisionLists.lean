import Std

/-! Keeping a permanent list for retired rows allows a single cumulative
charge per blocker, regardless of how often a surviving row is tested. -/
namespace LinearMatroid.CollisionLists

/-- Each pair counts total and contaminated occurrences of an overloaded
label. Its clean occurrences are bounded by b. -/
theorem load (b : Nat) (xs : List (Nat × Nat))
    (high : ∀ p ∈ xs, 2*b < p.1 ∧ p.1 ≤ b + p.2) :
    (xs.map Prod.fst).sum ≤ 2*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have := high p (by simp)
    have := ih (fun q h => high q (by simp [h]))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Newly accepted lists must fit together with every old occurrence. -/
theorem retired (cap init : Nat) (xs : List Nat) (start : init ≤ cap)
    (test : ∀ l x r, xs = l ++ x :: r → 0 < x → init + l.sum + x ≤ cap) :
    init + xs.sum ≤ cap := by
  induction xs generalizing init with
  | nil => simpa
  | cons x xs ih =>
    have now : init + x ≤ cap := by
      by_cases h : 0 < x
      · simpa using test [] x xs rfl h
      omega
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih (init + x) now
    intro l y r e hy
    have z := test (x :: l) y r (by simp [e]) hy
    simpa [Nat.add_assoc] using z

/-- Each step takes a current bill x to y, consuming a disjoint charge
h and paying a growth factor f. -/
inductive Schedule : Rat → Rat → Rat → Rat → Prop
  | done (x : Rat) : Schedule x x 0 1
  | more {x y z h t f g : Rat} (one : 1 ≤ f) (pos : 0 ≤ h)
      (step : y ≤ f*x + h) (rest : Schedule y z t g) :
      Schedule x z (h+t) (f*g)

theorem cumulative {x y h f : Rat} (s : Schedule x y h f) :
    1 ≤ f ∧ 0 ≤ h ∧ y ≤ f * (x+h) := by
  induction s with
  | done => simp; grind
  | @more x y z a t r g one pos step rest ih =>
    obtain ⟨hg,ht,hz⟩ := ih
    have := Rat.mul_le_mul_of_nonneg_right one (show 0 ≤ g by grind)
    have := Rat.mul_le_mul_of_nonneg_right one (show 0 ≤ a+t by grind)
    have aux : y+t ≤ r*(x+(a+t)) := by grind
    have := Rat.mul_le_mul_of_nonneg_left aux (show 0 ≤ g by grind)
    grind

end LinearMatroid.CollisionLists
