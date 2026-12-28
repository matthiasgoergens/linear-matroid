import LinearMatroid.BlockSponsor
import LinearMatroid.ParallelTree

/-! One solved mask and all its one-bit neighbours. -/
namespace LinearMatroid.FilterChanges
open Classical ReleaseTail BlockSponsor HiddenFrame
noncomputable section
variable {α : Type}

def toggle (j : α) (S : Mask α) : Mask α :=
  fun i => if i = j then ¬ S i else S i

def cost (f : α → Mask α → Bool) (j i : α) (S : Mask α) : Rat :=
  if f i S = f i (toggle j S) then 0 else 1

/-- Each column of the sensitivity matrix has expected weight at most
1/p. Only the bound on sampled changes is needed. -/
theorem sparse (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f : α → Mask α → Bool) (own : ∀ i S, f i (add i S) = f i S)
    (j : α) (xs : List α) (nd : xs.Nodup)
    (one : ∀ S, totalPay (fun i => gated i (cost f j i)) xs S ≤ 1) :
    p * mean p (totalPay (cost f j) xs) xs (fun _ => False) ≤ 1 := by
  have stable (i : α) (S : Mask α) : cost f j i (add i S) = cost f j i S := by
    unfold cost
    rw [own i S]
    have e : add i (toggle j (add i S)) = add i (toggle j S) := by
      funext x
      by_cases h : x = i <;> simp [add,toggle,h]
    rw [← own i (toggle j (add i S)),e,own]
  rw [← BlockSponsor.charge p (cost f j) stable xs nd]
  let g := totalPay (fun i => gated i (cost f j i)) xs
  suffices aux : ∀ (ys : List α) (S : Mask α), mean p g ys S ≤ 1 from aux xs _
  intro ys
  induction ys with
  | nil => exact one
  | cons i ys ih =>
    intro S
    have h := avgLe lo hi (ih S) (ih (add i S))
    rw [mean]; exact Rat.le_trans h (by unfold avg; grind)

/-- A search reaching a later absent label j pays for the reverse
change. Both thresholds use sampled predecessors only. -/
theorem reverseVisit (M : Rank α) (A B : Mask α) (i j : α)
    (prefixes : Sub A B) (live : ¬ Sp M A i)
    (together : Sp M (add j A) i) : Sp M (add i B) j :=
  up (exch together live) (fun _ h => h.imp_right (prefixes _))

/-- An already present earlier label cannot be reached. -/
theorem earlier (M : Rank α) (A : Mask α) (i j : α)
    (live : ¬ Sp M A i) (together : Sp M (add j A) i) :
    ¬ Sp M A j := fun h => live (substSpan together h)

/-- If j changes the decision at i, then after i enters the scan,
j is spanned and cannot change any later decision. -/
theorem once (M : Rank α) (i j k : α) (A B : Mask α)
    (later : Sub (add i A) B)
    (first : Sp M (add j A) i) (was : ¬ Sp M A i)
    (second : Sp M (add j B) k) : Sp M B k :=
  substSpan second (up (exch first was) later)

/-- P is the actual cheaper-set mask, C the labels forced to the front.
The explicit self-exclusion makes the test independent of its own bit. -/
def pred (C : Mask α) (P : α → Mask α) (i : α) (S : Mask α) : Mask α :=
  fun x => x ≠ i ∧ ((C x ∧ ¬ S x) ∨ (S x ∧ P i x))

def decision (M : Rank α) (C : Mask α) (P : α → Mask α) (i : α) (S : Mask α) :=
  decide (Sp M (pred C P i S) i)

theorem independent (M : Rank α) (C : Mask α) (P : α → Mask α) (i : α) (S : Mask α) :
    decision M C P i (add i S) = decision M C P i S := by
  unfold decision
  rw [show pred C P i (add i S) = pred C P i S by
    funext x; by_cases h : x = i <;> simp [pred,add,h]]

theorem pivot (M : Rank α) (C : Mask α) (P : α → Mask α) (i j : α) (S : Mask α)
    (flip : decision M C P i S ≠ decision M C P i (toggle j S)) :
    let A := fun x => x ≠ j ∧ pred C P i S x
    i ≠ j ∧ ¬Sp M A i ∧ Sp M (add j A) i := by
  intro A
  have diff : ¬(Sp M (pred C P i S) i ↔ Sp M (pred C P i (toggle j S)) i) := by
    intro h
    exact flip (by simp [decision,h])
  have eq (x : α) (h : x ≠ j) : pred C P i (toggle j S) x ↔ pred C P i S x := by
    simp [pred,toggle,h]
  have ne : i ≠ j := by
    intro e
    apply diff
    rw [show pred C P i S = pred C P i (toggle j S) by
      funext x
      by_cases h : x = j
      · simp [pred,h,e]
      exact propext (eq x h).symm]
  refine ⟨ne,fun sp => diff ⟨fun _ => up sp (fun x h => (eq x h.1).mpr h.2),
    fun _ => up sp (fun _ h => h.2)⟩,?_⟩
  apply Classical.byContradiction
  intro no
  apply diff
  constructor
  · intro h
    exact False.elim (no (up h (fun x hx => by unfold add A; grind)))
  · intro h
    apply False.elim
    apply no
    refine up h (fun x hx => ?_)
    by_cases g : x = j
    · exact .inl g
    exact .inr ⟨g,(eq x g).mp hx⟩

theorem expected (M : Rank α) (C : Mask α) (P : α → Mask α)
    (total : ∀ i k, i ≠ k → P k i ∨ P i k)
    (trans : ∀ i k x, P k i → P i x → P k x)
    (asym : ∀ i k, P k i → ¬ P i k)
    (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (j : α) (xs : List α) (nd : xs.Nodup) :
    p * mean p (totalPay (cost (decision M C P) j) xs) xs (fun _ => False) ≤ 1 := by
  apply sparse p lo hi _ (independent M C P) j xs nd
  intro S
  let F := fun i => S i ∧ decision M C P i S ≠ decision M C P i (toggle j S)
  have order (i k : α) (a : F i) (b : F k) (lt : P k i) : False := by
    obtain ⟨ni,free,first⟩ := pivot M C P i j S a.2
    obtain ⟨_,no,second⟩ := pivot M C P k j S b.2
    apply no
    refine once M i j k _ _ ?_ first free second
    intro x hx
    rcases hx with e | ⟨ne,d,h⟩
    · subst x
      exact ⟨ni,fun h => asym i k lt (by grind),Or.inr ⟨a.1,lt⟩⟩
    · refine ⟨ne,?_,?_⟩
      · intro e
        subst x
        rcases h with h|h
        · exact h.2 b.1
        exact asym i k lt h.2
      exact h.imp_right fun u => ⟨u.1,trans i k x lt u.2⟩
  let v := fun i => gated i (cost (decision M C P) j i) S
  have zero (i : α) (a : ¬F i) : v i = 0 := by
    simp only [v,gated,cost]
    unfold F at a
    split <;> grind
  change (xs.map v).sum ≤ 1
  induction xs with
  | nil => simp; decide
  | cons i rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    by_cases a : F i
    · have z : (rest.map v).sum = 0 := by
        have all (k : α) (mem : k ∈ rest) : v k = 0 := by
          apply zero
          intro b
          rcases total i k (by grind) with lt|lt
          · exact order i k a b lt
          exact order k i b a lt
        clear ih tail fresh nd
        induction rest with
        | nil => rfl
        | cons k l rec =>
          simp [all k (by simp),rec (fun y hy => all y (by simp [hy]))] <;> grind
      rw [z]; simp [v,gated,cost,a.1,a.2] <;> grind
    · rw [zero i a]; have := ih tail; grind

end
end LinearMatroid.FilterChanges
