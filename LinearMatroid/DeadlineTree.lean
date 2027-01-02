import LinearMatroid.HiddenFrame

/-! A tree of mutual spanning explanations propagates the largest
feasible deadlines. Prices increase in the original primal order. -/
namespace LinearMatroid.DeadlineTree
open HiddenFrame
variable {α : Type}

/-- Any directed chain of valid links gives a lower bound. A direct
support starts a chain. -/
inductive Reach (start : α → Nat) (link : α → α → Nat → Prop)
    (t : Nat) : α → Prop where
  | seed (x : α) (ok : t ≤ start x) : Reach start link t x
  | step {x y : α} {c : Nat} (pre : Reach start link t x)
      (edge : link x y c) (ok : t ≤ c) : Reach start link t y

/-- The bottleneck property of a maximum spanning tree implies these
local inequalities even on the links outside the tree. -/
theorem maximal {start d : α → Nat} {link : α → α → Nat → Prop}
    (direct : ∀ x, start x ≤ d x)
    (cross : ∀ x y c, link x y c → min (d x) c ≤ d y)
    {t : Nat} {x : α} (h : Reach start link t x) : t ≤ d x := by
  induction h with
  | seed x ok => exact Nat.le_trans ok (direct x)
  | step _ e ok ih => exact Nat.le_trans (Nat.le_min.mpr ⟨ih,ok⟩) (cross _ _ _ e)

/-- For tree edges, parent depth decreases even when prices tie.
This proves attainability at the value stored at every vertex. -/
theorem realize {start d depth : α → Nat} {link : α → α → Nat → Prop}
    (tree : ∀ y, d y ≤ start y ∨ ∃ x c,
      depth x < depth y ∧ link x y c ∧ d y ≤ min (d x) c)
    (y : α) (t : Nat) (ok : t ≤ d y) : Reach start link t y := by
  generalize hx : depth y = n
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    rcases tree y with h | ⟨x,c,lt,e,cap⟩
    · exact .seed y (Nat.le_trans ok h)
    have both := Nat.le_min.mp (Nat.le_trans ok cap)
    exact .step (ih (depth x) (by omega) x both.1 rfl) e both.2

/-- The predecessor mask contains the optional parent, and the
coordinates priced at or above the deadline. The two exceptions
a,b can be repeated. -/
theorem explain (M : Rank α) (S D : Mask α) (price : α → Nat)
    (x a b : α) (t : Nat)
    (sp : Sp M S x)
    (pred : ∀ z, S z → t ≤ price z → D z)
    (low : ∀ z, S z → price z < t → z = a ∨ z = b) :
    Sp M (add a (add b D)) x := by
  apply up sp
  intro z hz
  by_cases h : t ≤ price z
  · exact .inr (.inr (pred z hz h))
  rcases low z hz (by omega) with e|e
  · exact .inl e
  · exact .inr (.inl e)

/-- Later deadlines preserve all column reports, since they only
remove rows from strict prefixes. -/
theorem preserve (M : Rank α) (old new : α → Nat)
    (later : ∀ x, old x ≤ new x) (y : α) (fixed : new y = old y)
    (win : ¬ Sp M (fun x => old x < old y) y) :
    ¬ Sp M (fun x => new x < new y) y := by
  intro h
  exact win (up h (fun x hx => by
    change new x < new y at hx
    exact Nat.lt_of_le_of_lt (later x) (by omega)))
end LinearMatroid.DeadlineTree
