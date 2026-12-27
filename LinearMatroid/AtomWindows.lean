import LinearMatroid.BlockPilot

/-! Disjoint intervals in a greedy scan charge disjoint increments
of a single potential on the hidden minimisers. -/
namespace LinearMatroid.AtomWindows
open BlockPilot SplitWidth Classical
noncomputable section
variable {β : Type}

/-- The pay of a block on an interval is the number of its winners.
Its cost increase at the final minimiser is a common lower forecast. -/
theorem deficit (before after frozen pay₀ pay₁ price₀ price₁ : Int)
    (left : before = pay₀ - price₀) (right : after = pay₁ - price₁)
    (decrease : frozen ≤ before) :
    (pay₁ - pay₀) - (after - frozen) ≤ price₁ - price₀ := by omega

/-- For an adjacent sensitive pair in distinct blocks, omitting
the first label leaves rank unchanged. Pay is in denominator units. -/
theorem swap (before after frozen rest rank pay₀ pay₁ price₀ price₁ unit : Int)
    (left : before = pay₀ - price₀) (right : after = pay₁ - price₁)
    (decrease : frozen ≤ before) (full : after + rest = rank)
    (omitted : rank ≤ frozen + rest) (one : pay₁ = pay₀ + unit) :
    unit ≤ price₁ - price₀ := by
  have := deficit _ _ _ _ _ _ _ left right decrease
  omega

theorem dominate (bits : List β) (u m : β → Int)
    (bound : ∀ j, u j ≤ m j) {a b : Mask β} (h : le a b) :
    price u bits b - price u bits a ≤ price m bits b - price m bits a := by
  induction bits with
  | nil => simp [price]
  | cons j js ih =>
    have := h j
    have := bound j
    simp only [price,List.map_cons,List.sum_cons] at ih ⊢
    by_cases x : a j <;> by_cases y : b j <;> simp [x,y] <;> first | omega | grind

structure Interval (β : Type) where
  start : Mask β
  stop : Mask β
  weight : β → Int
  lost : Int

inductive Chain (m : β → Int) (bits : List β) :
    Mask β → List (Interval β) → Mask β → Prop
  | done {a b} (h : le a b) : Chain m bits a [] b
  | step {a b i tail} (gap : le a i.start) (up : le i.start i.stop)
      (charge : i.lost ≤ price i.weight bits i.stop - price i.weight bits i.start)
      (bound : ∀ j, i.weight j ≤ m j)
      (rest : Chain m bits i.stop tail b) : Chain m bits a (i::tail) b

theorem pack {m : β → Int} {bits : List β} {a b : Mask β} {xs : List (Interval β)}
    (nonneg : ∀ j, 0 ≤ m j) (h : Chain m bits a xs b) :
    (xs.map Interval.lost).sum ≤ price m bits b - price m bits a := by
  have mono {s t : Mask β} (sub : le s t) : price m bits s ≤ price m bits t := by
    have e := dominate bits (fun _ => 0) m nonneg sub
    have z (u : Mask β) : price (fun _ => 0) bits u = 0 := by
      simp only [price,ite_self]
      suffices ∀ l : List β, (l.map (fun _ => (0:Int))).sum = 0 from this bits
      intro l
      induction l <;> simp_all
    rw [z,z] at e
    omega
  induction h with
  | done h => have := mono h; simp; omega
  | step gap up charge bound _ ih =>
    have := dominate bits _ m bound up
    have := mono gap
    rw [List.map_cons,List.sum_cons]; omega

/-- If neither endpoint is exposed, identical predictions against
the two opposite winner masks make two mistakes in total. -/
def err (x y : Bool) := if x = y then 0 else 1

theorem fair (x y : Bool) :
    err x true + err y false + (err x false + err y true) = 2 := by
  cases x <;> cases y <;> decide

end
end LinearMatroid.AtomWindows
