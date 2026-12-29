import LinearMatroid.LocalRecord

namespace LinearMatroid.ReportGame

/-- Unnormalised scores. At a split charge the price times the
mass reaching the node. A leaf may optimise its own partial report. -/
inductive Play {S : Type} (split : S → S → S → Prop)
    (pay charge : S → Rat) : S → Rat → Prop where
  | stop (s) : Play split pay charge s (pay s)
  | ask {s l r x y} : split s l r →
      Play split pay charge l x → Play split pay charge r y →
      Play split pay charge s (x + y - charge s)

variable {S : Type} {split : S → S → S → Prop} {pay charge : S → Rat}

/-- A single potential rules out profitable experiments of every depth. -/
theorem sound (f : S → Rat) (stop : ∀ s, pay s ≤ f s)
    (step : ∀ s l r, split s l r → f l + f r ≤ f s + charge s)
    {s x} (t : Play split pay charge s x) : x ≤ f s := by
  induction t with
  | stop s => exact stop s
  | @ask s l r x y h _ _ a b =>
    have := step s l r h
    grind

/-- Conversely any attained optimal value function works. -/
theorem complete (f : S → Rat) (attain : ∀ s, Play split pay charge s (f s))
    (best : ∀ s x, Play split pay charge s x → x ≤ f s) :
    (∀ s, pay s ≤ f s) ∧
    (∀ s l r, split s l r → f l + f r ≤ f s + charge s) := by
  refine ⟨fun s => best s _ (.stop s), ?_⟩
  intro s l r h
  have := best s _ (.ask h (attain l) (attain r))
  grind

/-- Aggregate counts after forcing every batch. At most one spill
per mistake. The fresh four-corner step then contracts by 7/8. -/
theorem rounds (n errors spill cost wrong child : Rat)
    (paid : 32*errors + cost ≤ n) (nonneg : 0 ≤ cost)
    (leak : spill ≤ errors) (transfer : wrong ≤ errors + spill)
    (square : 2*child ≤ n + 12*wrong) :
    16*wrong ≤ n ∧ 8*child ≤ 7*n := by grind

end LinearMatroid.ReportGame
