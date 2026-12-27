import LinearMatroid.LayoutSlack

/-! Bounding a new layout gap by a local deficit and two endpoint deficits. -/
namespace LinearMatroid.GapMerge
open LocalOrder LayoutSlack Classical
noncomputable section
variable {α : Type} (M : Rank α) (xs : List α)

theorem counts {A X D E : Mask α} (ax : Sub A X) (_xd : Sub X D) :
    let O : Mask α := fun _ => False
    inside M xs O A E + inside M xs A X D ≤
      inside M xs O X E + tally (fun x t => pick M O D x t ∧ ¬pick M O E x t) xs := by
  let O : Mask α := fun _ => False
  intro
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have localWin (h : X x ∧ pick M A D x t) :
        ¬ A x ∧ pick M O D x t := by
      refine ⟨?_, h.2.1, Rank.smaller ?_ h.2.2⟩
      · intro hx
        have e : add x (pool A D t) = pool A D t := by
          funext y
          apply propext
          exact ⟨fun h => h.elim (fun eq => .inl (eq.symm ▸ hx)) id, Or.inr⟩
        have r := h.2.2
        rw [e] at r
        omega
      · exact fun _ h => Or.imp False.elim id h
    have a := ax x
    simp only [inside,tally] at ih ⊢
    unfold O at localWin
    split <;> split <;> split <;> split <;> grind

theorem triangle (full : ∀ x, x ∈ xs) {A X D E : Mask α}
    (ax : Sub A X) (xd : Sub X D) (de : Sub D E) :
    let O : Mask α := fun _ => False
    deficit M xs O X E ≤ deficit M xs O A E + deficit M xs A X D + deficit M xs O D E := by
  have a := counts M xs (E := E) ax xd
  have b := additions M xs full (A := fun _ => False) (fun _ h => h.elim) de
  dsimp only [deficit] at *
  rw [M.zero] at *
  omega

/-- Cost from one exceptional gap at one level, summed over all offsets. -/
theorem offsetCharge (b s g : Nat) (hs : 0 < s) :
    ((List.range s).map (fun u => if g % s = u then b*s else 0)).sum = b*s := by
  have a := offsets [(g,b*s)] hs
  have eq : toll [(g,b*s)] s = (fun u => if g % s = u then b*s else 0) := by
    funext u
    simp [toll]
  rw [eq] at a
  simpa using a

end
end LinearMatroid.GapMerge
