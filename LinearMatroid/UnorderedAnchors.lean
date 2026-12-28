import LinearMatroid.AnchorLinks

/-! One pilot. A witness either shortens after adjoining the pilot,
or passes every local test. No ordering of the tests is required. -/
namespace LinearMatroid.UnorderedAnchors
open Freeze LinkPeel RowStars HiddenFrame
variable {α : Type} {M : Rank α} {B R J L : Mask α} {x i : α}

/-- Zero row marginal over the pilot through x allows us to restore i. -/
theorem shorten (row : B i) (mem : J i) (yes : wins M B J L x)
    (late : linked M B (add x L) (add i R) i) :
    wins M B (join R (eraseRow J i)) L x := by
  by_cases ri : R i
  · exact liftWin (by intro y a; simp [join,eraseRow]; grind) yes
  have ne : x ≠ i := by
    intro same
    subst x
    apply late
    unfold Sp
    rw [show add i (before B (add i R) (add i L)) = before B (add i R) (add i L) by
      funext y; simp [before,add]; grind]
    exact Nat.le_refl _
  refine ⟨fun t => yes.1 ⟨t.1,fun a => t.2 (.inr ⟨a,ne⟩)⟩,?_⟩
  let A := before B (join R J) L
  have base : Sub (add x A) (before B (add i R) (add x L)) := by
    intro y; simp [A,before,add,join]; grind
  have u := Rank.smaller base (Nat.lt_of_not_ge late)
  have v : M.r A < M.r (add x A) :=
    (liftWin (T := join R J) (fun _ h => Or.inr h) yes).2
  have := M.step i A
  rw [show before B (join R (eraseRow J i)) L = add i A by
        funext y; simp [A,before,join,eraseRow,add]; grind,
      show add x (add i A) = add i (add x A) by funext y; simp [add,or_left_comm]]
  omega

/-- Each test can use its own subset of earlier labels. -/
theorem dichotomy (rows : Sub J B) (yes : wins M B J L x)
    (minimal : ∀ i, J i → ¬ wins M B (eraseRow J i) L x)
    (test : α → Mask α)
    (info : ∀ i, J i → ¬ R i →
      Sub (test i) L ∨ linked M B (add x L) (add i R) i) :
    (∃ i, J i ∧ wins M B (join R (eraseRow J i)) L x) ∨
      (∀ i, J i → ¬ R i ∧ linked M B (test i) J i) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h i mem
  have out : ¬ R i := fun ri => h ⟨i,mem,liftWin
    (by intro y a; simp [join,eraseRow]; grind) yes⟩
  refine ⟨out,?_⟩
  rcases info i mem out with early | late
  · exact essential early (rows i mem) yes (minimal i mem)
  · exact False.elim (h ⟨i,mem,shorten (rows i mem) mem yes late⟩)

/-- A candidate earliest row has no strictly different nominee in
its outgoing support. This can be checked without knowing the dates. -/
def candidate (J : Mask α) (z : α → α) (touch : α → α → Prop) (i : α) :=
  ∀ j, J j → touch (z i) j → z j = z i

theorem repeated (z : α → α) (touch : α → α → Prop) (date : α → Nat)
    (strict : ∀ a b, date a = date b → a = b)
    (minimum : ∀ j, J j → date (z i) ≤ date (z j))
    (nominated : ∀ j, J j → touch (z i) j → date (z j) ≤ date (z i))
    (second : ∃ j, J j ∧ j ≠ i ∧ touch (z i) j) :
    candidate J z touch i ∧ ∃ j, J j ∧ j ≠ i ∧ z j = z i := by
  have good : candidate J z touch i :=
    fun j a b => strict _ _ (Nat.le_antisymm (nominated j a b) (minimum j a))
  obtain ⟨j,a,b,c⟩ := second
  exact ⟨good,j,a,b,good j a c⟩

end LinearMatroid.UnorderedAnchors
