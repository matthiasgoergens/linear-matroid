import Std

namespace LinearMatroid.PilotOrders
variable {α : Type}

/-- A fixed tape can request advice bits (private fields and retained
nonpilot answers) or a comparison to be replayed from a surrogate. -/
inductive Replay (α : Type)
  | done
  | bit (left right : Replay α)
  | ask (x y : α) (left right : Replay α)

/-- Transcript cylinder constraints may be strengthened by hit flags. -/
inductive Consistent (lt : α → α → Bool) : Replay α → List Bool → List Bool → Prop
  | done : Consistent lt .done [] []
  | bit {l r z w} (b : Bool) :
      Consistent lt (if b then l else r) z w →
      Consistent lt (.bit l r) (b::z) (b::w)
  | ask {l r z w x y} :
      Consistent lt (if lt x y then l else r) z w →
      Consistent lt (.ask x y l r) z (lt x y::w)

def replay (lt : α → α → Bool) : Replay α → List Bool → List Bool
  | .done, _ => []
  | .bit _ _, [] => []
  | .bit l r, b :: z => b :: (if b then replay lt l z else replay lt r z)
  | .ask x y l r, z => lt x y :: (if lt x y then replay lt l z else replay lt r z)

theorem recover (lt : α → α → Bool) (t : Replay α) (z w : List Bool)
    (ok : Consistent lt t z w) : replay lt t z = w := by
  induction ok with
  | done => rfl
  | bit b _ ih => cases b <;> simpa [replay] using ih
  | @ask l r z w x y _ ih =>
    cases h : lt x y <;> simpa [replay,h] using ih

theorem unique (lt : α → α → Bool) (t : Replay α) (z w v : List Bool)
    (a : Consistent lt t z w) (b : Consistent lt t z v) : w = v :=
  (recover lt t z w a).symm.trans (recover lt t z v b)

end LinearMatroid.PilotOrders
