import LinearMatroid.RangeCube

/-! A common earlier placement, reached in batches from either end.
Slots are auxiliary integers in the proof, never input weights. -/
namespace LinearMatroid.AnchorRounds
open ChainRange RangeUnion Classical
noncomputable section
variable {α : Type}

def earlier (a : α → Nat) : Rel α := fun x y => a x < a y

def mix (a b : α → Nat) (S : Mask α) (x : α) :=
  if S x then b x else a x

def ordered (p : Rel α) (a : α → Nat) := ∀ x y, p x y → a x < a y

def distinct (a b : α → Nat) :=
  ∀ x y, x ≠ y → ∀ i j, (i = a x ∨ i = b x) → (j = a y ∨ j = b y) → i ≠ j

variable {p : Rel α} {a b : α → Nat}

theorem legal (sep : distinct a b) (S : Mask α)
    (ok : ordered p (mix a b S)) : Ext p (earlier (mix a b S)) := by
  refine ⟨⟨fun _ => Nat.lt_irrefl _,fun h k => Nat.lt_trans h k⟩,?_,fun h => ok _ _ h⟩
  intro x y ne
  have := sep x y ne (mix a b S x) (mix a b S y)
    (by unfold mix; split <;> simp) (by unfold mix; split <;> simp)
  unfold earlier; omega

/-- If a predecessor could block a move, it has a strictly smaller round. -/
def valid (p : Rel α) (a b : α → Nat) (round : α → Nat) :=
  ∀ x y, p x y → b y ≤ a x → round x < round y

def moved (round : α → Nat) (i : Nat) (S : Mask α) : Mask α :=
  fun x => round x < i ∨ (round x = i ∧ S x)

theorem batch (oa : ordered p a) (ob : ordered p b) (early : ∀ x, b x ≤ a x)
    {round : α → Nat} (ok : valid p a b round) (i : Nat) (S : Mask α) :
    ordered p (mix a b (moved round i S)) := by
  intro x y xy
  have := oa x y xy
  have := ob x y xy
  have := early x
  have := ok x y xy
  unfold mix moved
  grind

/-- All newly gained labels can choose their earlier slots independently. -/
theorem cube (M : Rank α) (early : ∀ x, b x ≤ a x) (S : Mask α) (x : α)
    (lost : ¬win M (earlier a) x) (won : win M (earlier b) x) :
    win M (earlier (mix a b S)) x ↔ S x := by
  have := early x
  constructor
  · intro h
    apply Classical.byContradiction; intro n
    apply lost
    refine Rank.smaller ?_ h
    intro y r
    have := early y
    unfold earlier mix at *
    grind
  · intro s
    refine Rank.smaller ?_ won
    intro y r
    have := early y
    unfold earlier mix at *
    grind

theorem noOtherGain (M : Rank α) (early : ∀ x, b x ≤ a x) (S : Mask α)
    (x y : α) (ne : y ≠ x) :
    win M (earlier (mix a b (add x S))) y → win M (earlier (mix a b S)) y := by
  intro h
  refine Rank.smaller ?_ h
  intro z r
  have := early z
  unfold earlier mix add at *
  grind

/-- A target gap is the unique shallowest gap in its feasible interval. -/
structure Placement (p : Rel α) (a b : α → Nat) where
  lo : α → Nat
  hi : α → Nat
  gap : Nat → Nat
  depth : Nat → Nat
  level : α → Nat
  mono : ∀ {i j}, i ≤ j → gap i ≤ gap j
  left : ∀ x, lo x ≤ gap (a x) ∧ lo x ≤ gap (b x)
  right : ∀ x, gap (a x) ≤ hi x ∧ gap (b x) ≤ hi x
  increasing : ∀ x y, p x y → lo x ≤ lo y ∧ hi x ≤ hi y
  best : ∀ x k, lo x ≤ k → k ≤ hi x → k ≠ gap (b x) →
    depth (gap (b x)) < depth k
  inside : ∀ x y, p x y → gap (b x) = gap (b y) → level x < level y

def meet (a b : α → Nat) (x : α) := min (a x) (b x)

theorem common (oa : ordered p a) (ob : ordered p b) :
    ordered p (meet a b) := by
  intro x y h
  have := oa x y h
  have := ob x y h
  unfold meet; omega

/-- From the input, process shallow gaps first. From the prediction,
process deep gaps first. Within a gap use forward levels in both passes. -/
theorem schedule (P : Placement p a b) (oa : ordered p a) (ob : ordered p b)
    (D H : Nat) (dep : ∀ x, P.depth (P.gap (b x)) ≤ D)
    (lev : ∀ x, P.level x < H) :
    valid p a (meet a b) (fun x => P.depth (P.gap (b x))*H + P.level x) ∧
    valid p b (meet a b) (fun x => (D-P.depth (P.gap (b x)))*H + P.level x) := by
  have lex (i j x y : Nat) (lt : i < j) (h : x < H) : i*H+x < j*H+y := by
    have := Nat.mul_le_mul_right H lt
    rw [Nat.succ_mul] at this
    omega
  constructor
  · intro x y h block
    have := oa x y h
    have := P.increasing x y h
    have := P.left y
    have := P.right x
    have m := P.mono (i := b y) (j := a x) (by unfold meet at block; omega)
    by_cases eq : P.gap (b x) = P.gap (b y)
    · have := P.inside x y h eq; simp only [eq]; omega
    exact lex _ _ _ _ (P.best x _ (by omega) (by omega) (Ne.symm eq)) (lev x)
  · intro x y h block
    have := ob x y h
    have := P.increasing x y h
    have := P.left y
    have := P.right x
    have m := P.mono (i := a y) (j := b x) (by unfold meet at block; omega)
    by_cases eq : P.gap (b x) = P.gap (b y)
    · have := P.inside x y h eq; simp only [eq]; omega
    have := P.best y (P.gap (b x)) (by omega) (by omega) eq
    have := dep x
    exact lex _ _ _ _ (by omega) (lev x)
end
end LinearMatroid.AnchorRounds
