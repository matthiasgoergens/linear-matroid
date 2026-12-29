import LinearMatroid.CutBarrier
import LinearMatroid.LocalOrder

namespace LinearMatroid.SwitchTimes

/-- A projected column wins when no combination of earlier columns
agrees with it on every free row. -/
def active {I C : Type} (x : I → Bool) (sums : C → I → Bool) (free : I → Prop) :=
  ¬∃ c, ∀ i, free i → sums c i = x i

theorem growing {I C : Type} {x : I → Bool} {sums : C → I → Bool} {a b : I → Prop}
    (sub : ∀ i, a i → b i) (h : active x sums a) : active x sums b := by
  rintro ⟨c,hc⟩
  exact h ⟨c, fun i hi => hc i (sub i hi)⟩

/-- Equal row and prefix counts. A kernel of dimension ≤ s permits
at most 2s mismatched bits in the whole packet. -/
theorem prefixError (k early late s : Nat)
    (rank : k ≤ early + s) (total : early + late = k) :
    k - early + late ≤ 2*s := by omega

/-- Once an ideal change is observed, block rank and offset suffice. -/
theorem recover (rank before after t : Nat) (step : after = before + t)
    (a : before ≤ rank) (b : rank < after) :
    rank - before < t ∧ before + (rank - before) = rank := by omega

/-- Monotonicity suffices for fixing an unchanged bit through an
entire interval of levels. -/
theorem unchanged {f : Nat → Prop} (lo i hi : Nat) (l : lo ≤ i) (r : i ≤ hi)
    (mono : (∀ a b, a ≤ b → f a → f b) ∨ (∀ a b, a ≤ b → f b → f a))
    (eq : f lo ↔ f hi) : f i ↔ f lo := by
  rcases mono with h|h
  · exact ⟨fun a => eq.mpr (h _ _ r a), h _ _ l⟩
  · exact ⟨h _ _ l, fun a => h _ _ r (eq.mp a)⟩

/-- Endpoint disagreement belongs to exactly one subinterval. -/
theorem bisect (a b c : Bool) (consistent : a = c → b = a) :
    (if a = b then 0 else 1 : Nat) + (if b = c then 0 else 1) =
      (if a = c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> simp_all

open LocalOrder
/-- Solve just the differing coordinates at a midpoint. Each bit
can have its own direction of monotonicity. -/
theorem solveMid {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (left right : Mask α)
    (stable : ∀ x t, (∃ a, xs = a ++ x::t) →
      (left x ↔ right x) → (takeItem M allItems x t ↔ left x)) :
    ∀ x t, (∃ a, xs = a ++ x::t) → ¬(left x ↔ right x) →
      (takeItem M allItems x t ↔ pick M (fun y => left y ∧ right y)
        (fun y => (left y ∨ right y) ∧ ¬(left y ∧ right y)) x t) := by
  have h := LocalOrder.residual M xs full (fun y => left y ∧ right y)
    (fun y => left y ∨ right y) (by
      intro x t e
      specialize stable x t e
      grind)
  intro x t e diff
  exact h x t e (by grind)

section
open Classical
noncomputable section
variable {α : Type}

/-- First copy is the original. Second copy supplies a parallel
mate on B, a series mate elsewhere. -/
def expanded (M : Rank α) (B : Mask α) (labels : List α) (A : Mask (α × Bool)) :=
  (labels.filter (fun x => decide (¬B x ∧ (A (x,false) ∨ A (x,true))))).length +
  M.r (fun x => if B x then A (x,false) ∨ A (x,true)
                           else A (x,false) ∧ A (x,true))

def middle (B X : Mask α) : Mask (α × Bool) :=
  fun p => if p.2 then ¬B p.1 else X p.1

theorem middleRank (M : Rank α) (B X : Mask α) (labels : List α) :
    expanded M B labels (middle B X) =
      (labels.filter (fun x => decide (¬B x))).length + M.r X := by
  have e : (fun x => if B x then middle B X (x,false) ∨ middle B X (x,true)
                             else middle B X (x,false) ∧ middle B X (x,true)) = X := by
    funext x
    simp [middle]
    split <;> grind
  unfold expanded
  rw [e]
  congr 3
  funext x
  simp [middle]
  grind

theorem middleWin (M : Rank α) (B X : Mask α) (labels : List α) (x : α) :
    expanded M B labels (middle B X) <
      expanded M B labels (add (x,false) (middle B X)) ↔
      M.r X < M.r (add x X) := by
  have e : add (x,false) (middle B X) = middle B (add x X) := by
    funext ⟨y,b⟩
    cases b <;> simp [middle,add]
  rw [e, middleRank, middleRank]
  omega

end
end
end LinearMatroid.SwitchTimes
