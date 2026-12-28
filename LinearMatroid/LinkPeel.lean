import LinearMatroid.ReleaseWitness
import LinearMatroid.RowStars

/-! Sparse pairs from an earlier set. A minimal release is cyclic in
the row matroid even after discarding earlier columns. -/
namespace LinearMatroid.LinkPeel
open RowStars HiddenFrame
variable {α : Type} {M : Rank α} {B J L P : Mask α} {i x : α}

def eraseRow (J : Mask α) (i : α) : Mask α := fun y => J y ∧ y ≠ i

/-- Dual closure on the rows at the cut P. -/
def linked (M : Rank α) (B P J : Mask α) (i : α) :=
  ¬ Sp M (before B J P) i

theorem essential (earlier : Sub P L) (row : B i)
    (yes : wins M B J L x) (no : ¬ wins M B (eraseRow J i) L x) :
    linked M B P J i := by
  have e : before B (eraseRow J i) L = add i (before B J L) := by
    funext y
    simp only [before,eraseRow,add]
    grind
  have uses : Sp M (add i (before B J L)) x := by
    by_cases same : x = i
    · subst x
      unfold Sp
      rw [show add i (add i (before B J L)) = add i (before B J L) by
        funext y; simp [add]]
      exact Nat.le_refl _
    · apply Nat.le_of_not_gt
      intro f
      rw [← e] at f
      exact no ⟨fun u => yes.1 ⟨u.1,fun a => u.2 ⟨a,same⟩⟩, f⟩
  have fresh : ¬ Sp M (before B J L) x := Nat.not_le_of_gt yes.2
  intro s
  exact fresh (substSpan uses (up s (fun _ a => a.imp_right (earlier _))))

/-- At each removed vertex the chosen partners hit all surviving
links. The list order, not the order of prices, controls the recursion. -/
def valid (short : Mask α → Prop) (M : Rank α) (B P : Mask α) (partners : α → Mask α)
    (core : Mask α) : List α → Prop
  | [] => True
  | i :: rest =>
    (∀ J : Mask α, short J → J i → Sub J (fun y => core y ∨ y ∈ i :: rest) →
      linked M B P J i → ∃ j, J j ∧ j ≠ i ∧ partners i j) ∧
    valid short M B P partners core rest

theorem cover (short : Mask α → Prop) (earlier : Sub P L) (rows : Sub J B) (yes : wins M B J L x)
    (minimal : ∀ i, J i → ¬ wins M B (eraseRow J i) L x)
    (core : Mask α) (partners : α → Mask α) (peel : List α)
    (small : short J)
    (inside : Sub J (fun y => core y ∨ y ∈ peel))
    (steps : valid short M B P partners core peel) :
    Sub J core ∨ ∃ i j, J i ∧ J j ∧ j ≠ i ∧ partners i j := by
  induction peel with
  | nil => exact .inl (fun y a => (inside y a).resolve_right (by simp))
  | cons i rest ih =>
    rw [valid] at steps
    by_cases h : J i
    · obtain ⟨j,a,b,c⟩ := steps.1 J small h inside
        (essential earlier (rows i h) yes (minimal i h))
      exact .inr ⟨i,j,h,a,b,c⟩
    · apply ih _ steps.2
      intro y a
      simpa [show y ≠ i by grind] using inside y a

/-- A surviving link cannot be hit by 3(k-1) partners. Instantiating
the disjoint explanation lemma on the dual row matroid gives k trials. -/
theorem trials (N : Rank α) (S : Mask α) (i : α) (k : Nat)
    (survives : ∀ z : List α, z.length ≤ (k-1)*3 →
      ∃ l : List α, l.Nodup ∧ l.length ≤ 3 ∧
        ReleaseWitness.witness N (fun _ => False) (eraseRow S i) i l ∧
        ∀ a ∈ l, a ∉ z) :
    ∃ L : List (List α), L.length = k ∧ L.flatten.Nodup ∧
      L.flatten.length ≤ k*3 ∧ ∀ l ∈ L, l.length ≤ 3 ∧
        ReleaseWitness.witness N (fun _ => False) (eraseRow S i) i l :=
  ReleaseWitness.pack N _ _ _ _ _ survives k (Nat.le_refl _)

/-- Loss from keeping only late winners. If a elements of P survive
in the projection to S, the remaining capacity there is |S|-a. -/
theorem bound (q s a total early miss covered : Nat)
    (subset : s ≤ q) (within : miss + a ≤ s)
    (split : total ≤ early + miss + covered) :
    total + (q-s) + a ≤ early + covered + q := by omega

/-- A dependent union has rank at least girth minus one. -/
theorem girth (q s a g total early miss covered : Nat)
    (subset : s ≤ q) (dep : g ≤ q-s+a+1)
    (within : miss + a ≤ s) (split : total ≤ early + miss + covered) :
    total + g ≤ early + covered + q + 1 := by omega

end LinearMatroid.LinkPeel
