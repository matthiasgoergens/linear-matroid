import LinearMatroid.LaminarScreen

/-! First failure of a relaxed greedy answer. Lists are expensive first.
A contracted ground set is represented by the mask K on the original labels. -/
namespace LinearMatroid.CyclicSplit
open Classical Freeze LaminarScreen
noncomputable section
variable {α : Type}

/-- On every cheap prefix before the failure, the relaxed count dominates
true rank and the selected labels are independent. Hence every decision agrees. -/
theorem agree (M : Rank α) (H : Mask α) (xs : List α)
    (dominates : ∀ t, (∃ a, xs = a ++ t) → M.r (seen allItems t) ≤ sizeOfMask H t)
    (indep : ∀ t, (∃ a, xs = a ++ t) → sizeOfMask H t ≤ M.r (seen H t))
    (full : List α) (covers : ∀ x, x ∈ full)
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) :
    H x ↔ takeItem M allItems x t := by
  have eq (u : List α) (h : ∃ a, xs = a ++ u) :
      sizeOfMask H u = tally (takeItem M allItems) u := by
    rw [greedy_rank]
    have upper := rankMono M full covers (U := seen H u) (V := seen allItems u)
      (fun _ p => ⟨p.1, trivial⟩)
    exact Nat.le_antisymm (Nat.le_trans (indep u h) upper) (dominates u h)
  have a := eq _ pos
  obtain ⟨b,e⟩ := pos
  have c := eq t ⟨b ++ [x], by simp [e]⟩
  simp only [sizeOfMask,tally] at a c
  by_cases p : H x <;> by_cases q : takeItem M allItems x t <;>
    simp [p,q] at a ⊢ <;> omega

def erase (X : Mask α) (x : α) : Mask α := fun y => X y ∧ y ≠ x

def CyclicFlat (M : Rank α) (K : Mask α) :=
  (∀ x, ¬ K x → M.r K < M.r (add x K)) ∧
  (∀ x, K x → M.r (erase K x) = M.r K)

/-- A circuit's closure is cyclic. The assumptions on C only require
that it has no coloops. The flatness proof uses the closure membership test. -/
theorem closure (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (C F : Mask α) (sub : Sub C F) (span : M.r C = M.r F)
    (closed : ∀ x, M.r (add x C) = M.r C → F x)
    (circuit : ∀ x, C x → M.r (erase C x) = M.r C) :
    CyclicFlat M F := by
  constructor
  · intro x hx
    have a := rankMono M xs full (U := add x C) (V := add x F)
      (fun y p => Or.imp id (sub y) p)
    have b := (M.step x C).1
    have c : M.r (add x C) ≠ M.r C := fun e => hx (closed x e)
    omega
  intro x _
  have a := rankMono M xs full (U := erase F x) (V := F) (fun _ p => p.1)
  have b := rankMono M xs full (U := erase C x) (V := erase F x)
    (fun y p => ⟨sub y p.1,p.2⟩)
  by_cases h : C x
  · have := circuit x h
    omega
  · have eq : erase C x = C := by funext y; simp only [erase]; grind
    rw [eq] at b
    omega

/-- Lift a flat of M/K with no coloops in its restriction.
For elements of K only cyclicity of K is needed, so K may start empty. -/
theorem lift (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (K F : Mask α) (sub : Sub K F)
    (old : ∀ x, K x → M.r (erase K x) = M.r K)
    (flat : ∀ x, ¬ F x → M.r F - M.r K < M.r (add x F) - M.r K)
    (cyc : ∀ x, F x → ¬ K x → M.r (erase F x) - M.r K = M.r F - M.r K) :
    CyclicFlat M F := by
  constructor
  · intro x hx
    have := flat x hx
    omega
  intro x hx
  by_cases h : K x
  · have d := M.diminish x (erase K x) (erase F x) (fun y p => ⟨sub y p.1,p.2⟩)
    have restore (A : Mask α) (ha : A x) : add x (erase A x) = A := by
      funext y
      simp only [add,erase]
      grind
    rw [restore K h, restore F hx, old x h] at d
    have := rankMono M xs full (U := erase F x) (V := F) (fun _ p => p.1)
    omega
  · have a := rankMono M xs full (U := K) (V := erase F x) (by
      intro y hy
      exact ⟨sub y hy, by grind⟩)
    have b := rankMono M xs full sub
    have := cyc x hx h
    omega

/-- B is the accumulated basis of K contracted in the relaxation N.
A strict gap in the remaining minor forces a strict original gap. -/
theorem gap (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (K B X : Mask α) (sub : Sub B K) (base : N.r B = M.r K)
    (difference : M.r (join K X) - M.r K < N.r (join B X) - N.r B) :
    M.r (join K X) < N.r (join K X) := by
  have := rankMono N xs full (U := join B X) (V := join K X)
    (fun y p => Or.imp (sub y) id p)
  omega

/-- Counts on A,B, their union and intersection. Two strict violations
cannot coexist when union and intersection satisfy their bounds. -/
theorem uniqueViolation (a b u i ra rb ru ri : Nat)
    (count : a+b = u+i) (submod : ru+ri ≤ ra+rb)
    (unionBound : u ≤ ru) (interBound : i ≤ ri) (viol : ra < a) : b ≤ rb := by
  omega

/-- The selected prefix S (including the contracted basis) witnesses
a gap on D, the cyclic core of the flat F of the original prefix.
c counts the coloops removed from F. -/
theorem coreGap (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (S D F : Mask α) (sub : Sub S F) (c : Nat)
    (failure : M.r F < N.r S)
    (exactRank : M.r F = M.r D + c) (unit : N.r F ≤ N.r D + c) :
    M.r D < N.r D := by
  have := rankMono N xs full sub
  omega

/-- An earlier witness is spanned by the later contracted prefix K.
The later pivot x survived loop removal, so its witness is different. -/
theorem separate (M : Rank α) (P K D W : Mask α) (x : α)
    (earlier : Sub P K) (span : ∀ y, D y → M.r (add y P) = M.r P)
    (active : M.r K < M.r (add x K)) (mem : W x) : D ≠ W := by
  intro e
  subst W
  have := Rank.smaller earlier active
  rw [span x mem] at this
  omega

end
end LinearMatroid.CyclicSplit
