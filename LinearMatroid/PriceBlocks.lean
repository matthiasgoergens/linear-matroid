import LinearMatroid.DotCells

/-! Certificates for transfers at a hidden price. -/
namespace LinearMatroid.PriceBlocks
open InversionMatch LocalOrder Freeze HiddenHierarchy DotCells
variable {α β : Type} {M : Rank α} {p q : Order α}

/-- The one-sided condition needed in the currently oriented minor. -/
def Separated (A : Supports M p) (block : α → β) :=
  ∀ x y b, block x = block y → p.pos x < p.pos y →
    ¬ win M p x → A.s y b → p.pos b < p.pos x

/-- After the local solves, winners are below their block gap, losers
above, and outside sources of exchanges into losers below that gap. -/
theorem ofGap (A : Supports M p) (block : α → β) (gap : β → Nat)
    (side : ∀ x, win M p x ↔ p.pos x ≤ gap (block x))
    (cross : ∀ y b, ¬ win M p y → A.s y b → block b ≠ block y →
      p.pos b ≤ gap (block y)) : Separated A block := by
  intro x y b same lt lose s
  rw [side, same] at lose
  have ly : ¬ win M p y := by rw [side]; omega
  by_cases h : block b = block y
  · have le := (side b).mp (A.ins y b s)
    rw [h] at le
    omega
  · have le := cross y b ly s h
    omega

/-- If the donor wins in the advanced order, its target wins in truth.
This needs only the relative order of the donor and potential blockers. -/
theorem transfer {A : Supports M p} {block : α → β} (sep : Separated A block)
    {x y : α} (same : block x = block y) (lt : p.pos x < p.pos y)
    (advance : ∀ b, p.pos b < p.pos x → q.pos b < q.pos y)
    (donor : win M q y) : win M p x := by
  apply Classical.byContradiction; intro lose
  exact Nat.not_lt_of_ge (A.span y)
    (Rank.smaller (fun b s => advance b (sep x y b same lt lose s)) donor)

/-- Moving in the other direction, a lost winner in the dual-support
formulation must see an inverted support edge. -/
theorem inversion (A : Supports M p) {y : α} (lose : ¬ win M p y)
    (gain : win M q y) : ∃ b, A.s y b ∧ q.pos y < q.pos b := by
  apply Classical.byContradiction; intro h
  apply Nat.not_lt_of_ge (A.span y)
  refine Rank.smaller ?_ gain
  intro b s
  change q.pos b < q.pos y
  have ne : q.pos b ≠ q.pos y := fun eq => lose (q.inj eq ▸ A.ins y b s)
  have h' : ¬ q.pos y < q.pos b := fun lt => h ⟨b,s,lt⟩
  omega

/-- Each quarter-shrinking round doubles the previous error budget
and can introduce three fresh charges per exceptional label. -/
theorem accumulation (e : Nat → Nat) (t : Nat) (start : e 0 = 0)
    (step : ∀ i, e (i+1) ≤ 2 * e i + 3*t) (i : Nat) :
    e i + 3*t ≤ 2^i * (3*t) := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc]
    have := step i
    omega
end LinearMatroid.PriceBlocks
