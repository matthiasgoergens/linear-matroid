import LinearMatroid.RangeCube

/-! Half-steps on a grid of integer cut prices. -/
namespace LinearMatroid.CutPrices
open Classical
noncomputable section
variable {α : Type}

/-- At threshold t, the two half-steps differ only on exact ties. -/
def half (score : α → Int) (t : Int) (side : Mask α) (up : Bool) : Mask α :=
  fun x => t < score x ∨ (t = score x ∧ (side x ↔ up = true))

theorem adjacent (s : α → Int) (t : Int) (A : Mask α) :
    half s t A true = half (fun x => s x + if A x then 1 else -1) t A false := by
  funext x
  by_cases a : A x <;> simp [half,a] <;> omega

def change (Y : Mask α → Int) (s : α → Int) (t : Int) (A : Mask α) :=
  Y (half s t A true) - Y (half s t A false)

/-- For an isolated tie the same two cube vertices work in every
direction. Only their orientation depends on the cut. -/
theorem isolated (Y : Mask α → Int) (s : α → Int) (A : Mask α)
    (x : α) (uniq : ∀ y, s y = s x → y = x) :
    let S : Mask α := fun y => s x < s y
    change Y s (s x) A =
      if A x then Y (add x S) - Y S else Y S - Y (add x S) := by
  let S : Mask α := fun y => s x < s y
  have on (u : Bool) (h : A x ↔ u = true) : half s (s x) A u = add x S := by
    funext y
    have := uniq y
    unfold half S add; grind
  have off (u : Bool) (h : ¬(A x ↔ u = true)) : half s (s x) A u = S := by
    funext y
    have := uniq y
    unfold half S; grind
  dsimp only [change]
  split
  · rw [on true (by simp_all),off false (by simp_all)]
  · rw [off true (by simp_all),on false (by simp_all)]

/-- On ties of any multiplicity the inside bits are added and the
outside bits removed. -/
theorem nonneg (Y : Mask α → Int) (s : α → Int) (A : Mask α) (t : Int)
    (mono : ∀ S T : Mask α, (∀ x, A x → S x → T x) →
      (∀ x, ¬A x → T x → S x) → Y S ≤ Y T) : 0 ≤ change Y s t A := by
  have h := mono (half s t A false) (half s t A true)
    (by unfold half; grind) (by unfold half; grind)
  unfold change; omega

/-- All changes along one axis cost a single range. -/
theorem line (Y : Mask α → Int) (A : Mask α) (t : Int) (s : Nat → α → Int)
    (step : ∀ i x, s (i+1) x = s i x + if A x then 1 else -1)
    (r : Int) (width : ∀ S T, Y S - Y T ≤ r) (n : Nat) :
    ((List.range n).map (fun i => change Y (s i) t A)).sum ≤ r := by
  suffices ((List.range n).map (fun i => change Y (s i) t A)).sum =
      Y (half (s n) t A false) - Y (half (s 0) t A false) from
    this ▸ width _ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    have eq : half (s n) t A true = half (s (n+1)) t A false := by
      rw [show s (n+1) = _ from funext (step n),adjacent]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,change,eq]
    omega

open ChainRange RangeCube RangeUnion
variable {p u : Rel α} {W : Mask α}

def pays (M : Rank α) (xs : List α) (u : Rel α) (W A S : Mask α) : Int :=
  count M (front (fun x => W x ∧ S x) u) A xs

/-- A positive step adds inside candidates and removes outside
candidates. Decompose through the intersection of the promotions. -/
theorem monotone (M : Rank α) (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (eu : Ext p u) (free : ∀ x, W x → ∀ y, ¬p y x) (A S T : Mask α)
    (inc : ∀ x, A x → S x → T x) (dec : ∀ x, ¬A x → T x → S x) :
    pays M xs u W A S ≤ pays M xs u W A T := by
  let a : Mask α := fun x => W x ∧ S x
  let b : Mask α := fun x => W x ∧ T x
  let c : Mask α := fun x => a x ∧ b x
  have down (x : α) (ax : A x) : win M (front a u) x → win M (front c u) x := by
    intro h
    refine Rank.smaller ?_ h
    intro y hy
    have := inc x ax
    unfold front c a b at *
    grind
  have up (x : α) (nx : ¬A x) : win M (front b u) x → win M (front c u) x := by
    intro h
    refine Rank.smaller ?_ h
    intro y hy
    have := dec x nx
    unfold front c a b at *
    grind
  have compare (l : List α) :
      count M (front a u) A l + count M (front b u) allItems l ≤
      count M (front b u) A l + count M (front c u) allItems l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have := down x
      have := up x
      simp only [count,sizeOfMask,tally,allItems] at ih ⊢
      grind
  specialize compare xs
  rw [total M (lawful eu free (S := b) (fun _ h => h.1)) nd full,
      total M (lawful eu free (S := c) (fun _ h => h.1.1)) nd full] at compare
  change (count M (front a u) A xs : Int) ≤ count M (front b u) A xs
  omega

/-- A single price collision with a distinct offset determines the
axis coordinate whenever the two signs differ. -/
theorem collision (a b i j : Int) (h : a+i = b-i) (k : a+j = b-j) : i = j := by omega

/-- Average of signed steps, used for the grid second moment. -/
theorem moment (a b : Int) : (a+b)^2 + (a-b)^2 = 2*a^2 + 2*b^2 := by grind
end
end LinearMatroid.CutPrices
