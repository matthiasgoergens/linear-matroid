import LinearMatroid.IntervalClient

namespace LinearMatroid.Deadline
open Classical
variable {α : Type}

/-- A token counts the neighbours left just before an outsider was
used in a generating sequence. A later block's outsider still has
the prompting neighbour in addition to all the counted neighbours. -/
theorem guard (remaining charged : Mask α) (xs : List α)
    (sub : Sub charged remaining)
    (prompt : ∃ x ∈ xs, remaining x ∧ ¬charged x)
    (ok : sizeOfMask remaining xs ≤ sizeOfMask charged xs) : False :=
  Nat.not_lt_of_ge ok (UnseenFlood.drops remaining charged xs sub prompt)

/-- The block-size check prevents a premature advance. -/
theorem complete (found block : Mask α) (xs : List α)
    (safe : Sub found block)
    (enough : sizeOfMask block xs ≤ sizeOfMask found xs) :
    ∀ x ∈ xs, block x → found x := by
  intro x hx h
  apply Classical.byContradiction
  intro bad
  exact guard block found xs safe ⟨x,hx,h,bad⟩ enough

/-- A closure rule can have both a contact requirement and an
upper bound on the remaining neighbours. -/
structure Rule (α : Type) where
  enabled : Mask α → Prop
  targets : Mask α
  mono : ∀ {A B}, Sub A B → enabled A → enabled B

inductive Reach (rules : Rule α → Prop) (seed : Mask α) : Mask α → Prop
  | start : Reach rules seed seed
  | fire {A} (prev : Reach rules seed A) (r : Rule α) (hr : rules r)
      (on : r.enabled A) : Reach rules seed (fun x => A x ∨ r.targets x)

theorem safe {rules : Rule α → Prop} {seed block : Mask α}
    (init : Sub seed block)
    (localSafe : ∀ r, rules r → ∀ A, Sub A block → r.enabled A → Sub r.targets block)
    {A : Mask α} (run : Reach rules seed A) : Sub A block := by
  induction run with
  | start => exact init
  | fire prev r hr on ih =>
    intro x hx
    exact hx.elim (ih x) (localSafe r hr _ ih on x)

/-- Saturation recovers a generating sequence even if fires are
reordered and additional rules are available at the later deadline. -/
theorem replay {rules extra : Rule α → Prop} {seed closed : Mask α}
    (included : ∀ r, rules r → extra r)
    (init : Sub seed closed)
    (fixed : ∀ r, extra r → r.enabled closed → Sub r.targets closed)
    {A : Mask α} (run : Reach rules seed A) : Sub A closed := by
  induction run with
  | start => exact init
  | fire prev r hr on ih =>
    intro x hx
    exact hx.elim (ih x) (fixed r (included r hr) (r.mono ih on) x)

theorem nested (sHelper sTarget u time later : Nat)
    (earlier : sHelper ≤ sTarget) (miss : sTarget < u)
    (rollback : u ≤ time) (pending : time ≤ later) :
    sHelper < later := by omega

end LinearMatroid.Deadline
