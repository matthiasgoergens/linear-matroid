import LinearMatroid.WitnessAnchors

/-! For one starting extension, advance exactly the losers as far as possible. -/
namespace LinearMatroid.BatchMaximum
open ChainRange RangeUnion AnchorRounds WitnessAnchors Classical
noncomputable section
variable {α : Type} {p v : Rel α} {xs : List α} {a b : α → Nat}

def earliest (M : Rank α) (p u v : Rel α) :=
  ∀ x y, win M u x → v x y →
    (win M u y ∧ u x y) ∨ (¬win M u y ∧ ∃ z, p z y ∧ (x = z ∨ u x z))

theorem maximum (M : Rank α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (ev : Ext p v) (opt : earliest M p (earlier a) v)
    (le : ∀ x, b x ≤ a x) (ok : ∀ S, Ext p (earlier (mix a b S))) :
    gains M (earlier a) (earlier b) xs ≤ gains M (earlier a) v xs := by
  let u := earlier a
  let L := fun x => ¬win M u x
  let w := earlier (mix a b L)
  have h (x) (lx : L x) (hx : win M (earlier b) x) : win M w x :=
    (cube M le L x lx hx).mpr lx
  have forced (x y : α) (hx : win M u x) (r : v x y) : w x y := by
    have out : ¬L x := fun q => q hx
    rcases opt x y hx r with ⟨hy,t⟩|⟨ly,z,zy,t⟩
    · have oy : ¬L y := fun q => q hy
      simpa [w,earlier,mix,out,oy] using t
    · have l : L y := ly
      have step := (ok (fun i => i = y)).keep zy
      have ne : z ≠ y := by rintro rfl; exact (ok L).irr _ ((ok L).keep zy)
      simp only [earlier,mix,ite_eq_right ne,ite_true] at step
      unfold w earlier mix
      rw [ite_eq_right out,ite_eq_left l]
      unfold earlier at t
      grind
  have keep (y) (hy : win M u y) (vy : win M v y) : win M w y := by
    refine Rank.smaller ?_ vy
    intro x r
    have ne : y ≠ x := by rintro rfl; exact (ok L).irr _ r
    exact ((ev.tot y x ne).resolve_left (fun q => (ok L).irr _ ((ok L).tr r (forced y x hy q))))
  have aux (l : List α) : gains M u (earlier b) l + count M v allItems l ≤
      gains M u v l + count M w allItems l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have sub : ¬win M u x → win M (earlier b) x → win M w x := h x
      have := keep x
      simp only [gains,count,allItems,sizeOfMask,tally] at ih ⊢
      grind
  have q := aux xs
  rw [total M ev nd full,show count M w allItems xs = M.r allItems from total M (ok L) nd full] at q
  exact Nat.le_of_add_le_add_right q

end
end LinearMatroid.BatchMaximum
