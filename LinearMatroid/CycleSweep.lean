import LinearMatroid.HiddenFrame
import LinearMatroid.FibreReplay

/-! CYCLE_SWEEP.md. Lists run expensive first, so t is the cheaper tail. -/
namespace LinearMatroid.CycleSweep
open Classical LocalOrder HiddenFrame Freeze
noncomputable section
variable {α : Type} {M : Rank α} {L Y : Mask α}

theorem spanned (M : Rank α) (A B : Mask α) (xs : List α)
    (span : ∀ z ∈ xs, B z → Sp M A z) :
    M.r (pool A B xs) = M.r A := by
  have eq := total M A B xs
  have zero : tally (pick M A B) xs = 0 := by
    clear eq
    induction xs with
    | nil => rfl
    | cons z t ih =>
      have no : ¬ pick M A B z t := fun h =>
        Nat.not_lt_of_ge (up (span z (by simp) h.1)
          (show Sub A (pool A B t) from fun _ => Or.inl)) h.2
      rw [tally, ite_eq_right no, ih (fun i hi => span i (by simp [hi]))]
  omega

/-- An earlier high competitor can be ignored when it is already
spanned by the permitted low labels D. -/
theorem witness (M : Rank α) (L Y D : Mask α) (t : List α) (y : α)
    (live : ¬ Sp M D y) (low : ∀ z ∈ t, L z → D z)
    (old : ∀ z ∈ t, Y z → Sp M D z) (hy : Y y) :
    takeItem M (join L Y) y t := by
  have r := spanned M D Y t old
  have b := M.step y (pool D Y t)
  have bigger : M.r (add y D) ≤ M.r (add y (pool D Y t)) := by
    have := total M (add y D) Y t
    rw [show pool (add y D) Y t = add y (pool D Y t) by
      funext z; simp [pool,add,or_assoc]] at this
    omega
  unfold Sp at live
  exact ⟨Or.inr hy, Rank.smaller (B := pool D Y t) (fun z h =>
    h.2.elim (fun e => Or.inl (low z h.1 e)) (fun e => Or.inr ⟨h.1,e⟩)) (by omega)⟩

def lowCount (M : Rank α) (L : Mask α) :=
  tally (fun x t => L x ∧ takeItem M allItems x t)

/-- Delete the other highs. The count of low winners can only rise.
This statement also works when Y is not spanned by L. -/
theorem bill (M : Rank α) (L Y : Mask α) (xs : List α)
    (disjoint : ∀ x, Y x → ¬ L x)
    (wins : ∀ a y t, xs = a ++ y::t → Y y → takeItem M (join L Y) y t) :
    lowCount M L xs + sizeOfMask Y xs ≤ M.r (seen (join L Y) xs) := by
  rw [← greedy_rank]
  unfold lowCount
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons x t ih =>
    have h := ih (fun a y b e => wins (x::a) y b (by simp [e]))
    have w := wins [] x t rfl
    have d := disjoint x
    have keep (l : L x) (v : takeItem M allItems x t) :
        takeItem M (join L Y) x t :=
      restrict_take (fun _ _ => trivial) (Or.inl l) v
    simp only [sizeOfMask,tally] at h ⊢
    grind

/-- The charged high labels may have arbitrary witnesses D, including
L minus one endpoint of each reversed induced matching edge. -/
theorem deficit (M : Rank α) (L Y : Mask α) (xs : List α)
    (full : ∀ z, z ∈ xs) (disjoint : ∀ y, Y y → ¬ L y)
    (span : ∀ y, Y y → Sp M L y)
    (cert : ∀ a y t, xs = a ++ y::t → Y y → ∃ D,
      ¬ Sp M D y ∧ (∀ z ∈ t, L z → D z) ∧ (∀ z ∈ t, Y z → Sp M D z)) :
    lowCount M L xs + sizeOfMask Y xs ≤ M.r L := by
  have b := bill M L Y xs disjoint (by
    intro a y t e h
    obtain ⟨D,f,g,i⟩ := cert a y t e h
    exact witness M L Y D t y f g i h)
  rw [show seen (join L Y) xs = pool L Y xs by
    funext z; simp [seen,join,pool,full], spanned M L Y xs (fun y _ => span y)] at b
  exact b

end
end LinearMatroid.CycleSweep
