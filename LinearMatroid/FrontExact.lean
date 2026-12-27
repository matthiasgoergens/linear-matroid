import LinearMatroid.FrontCut

/-! Exactly characterise the independent batch cap by marked frontiers. -/
namespace LinearMatroid.FrontExact
open ChainRange RangeUnion AnchorRounds CutDecoding FrontCut Classical
noncomputable section
variable {α : Type} {p : Rel α} {a b : α → Nat} {M : Rank α}

/-- Every score is realised or exceeded by one independent batch. -/
theorem realise (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs)
    (start : Ext p (earlier a)) (S : Mask α) :
    ∃ t b : α → Nat, earlier t = earlier a ∧ (∀ x, b x ≤ t x) ∧
      (∀ T, Ext p (earlier (mix t b T))) ∧
      sizeOfMask (leak M p a S) xs ≤ WitnessAnchors.gains M (earlier a) (earlier b) xs := by
  obtain ⟨t,k,e,dec,ok,view⟩ := slots xs full start
  let b := mix t k S
  refine ⟨t,b,e,?_,?_,?_⟩
  · intro x; unfold b mix; split <;> simp [dec]
  · intro T
    have h : mix t b T = mix t k (fun x => T x ∧ S x) := by
      funext x; unfold b mix; grind
    rw [h]; exact ok _
  have loss (x) (l : leak M p a S x) : ¬win M (earlier b) x := by
    have h : (fun z => earlier b z x) = offer p (before a x) S x :=
      funext fun z => propext (view S x l.1 z)
    unfold win; rw [h]; exact Nat.not_lt_of_ge l.2.2
  have aux (l : List α) : sizeOfMask (leak M p a S) l + count M (earlier b) allItems l ≤
      WitnessAnchors.gains M (earlier a) (earlier b) l + count M (earlier a) allItems l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have w : leak M p a S x → win M (earlier a) x := fun r => r.2.1
      have z := loss x
      have yes : allItems x := trivial
      simp only [sizeOfMask,tally,count,WitnessAnchors.gains] at *
      grind
  have h := aux xs
  have endOrder : Ext p (earlier b) := ok S
  rw [total M start nd full,total M endOrder nd full] at h
  exact Nat.le_of_add_le_add_right h

/-- Marking just the new winners scores at least the gain. -/
theorem score (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs)
    (early : ∀ x, b x ≤ a x) (ok : ∀ T, Ext p (earlier (mix a b T))) :
    WitnessAnchors.gains M (earlier a) (earlier b) xs ≤
      sizeOfMask (leak M p a (gain M a b)) xs := by
  have start : Ext p (earlier a) := by
    have h : mix a b (fun _ => False) = a := by funext x; simp [mix]
    rw [← h]; exact ok _
  have finish : Ext p (earlier (slot M a b allItems)) := ok _
  rw [← volume early start finish xs nd full]
  have sub (x) (v : victim M a b x) : leak M p a (gain M a b) x := by
    refine ⟨fun g => g.1 v.1, covers ok (gain M a b) x ?_⟩
    have h : slot M a b (gain M a b) = slot M a b allItems := by
      unfold slot
      rw [show (fun x => gain M a b x ∧ gain M a b x) =
        (fun x => gain M a b x ∧ allItems x) by funext x; simp [allItems]]
    unfold dropBit; rw [h]; exact v
  suffices ∀ l, sizeOfMask (victim M a b) l ≤ sizeOfMask (leak M p a (gain M a b)) l from this xs
  intro l
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := sub x
    simp only [sizeOfMask,tally] at *
    grind

theorem exactCap (xs : List α) (nd : xs.Nodup) (full : ∀ z, z ∈ xs) (D : Nat) :
    WitnessAnchors.cap M p xs D ↔
      ∀ a, Ext p (earlier a) → ∀ S, sizeOfMask (leak M p a S) xs ≤ D := by
  constructor
  · intro h a start S
    obtain ⟨t,b,e,dec,ok,upper⟩ := realise (M := M) xs nd full start S
    have g := h t b dec ok
    rw [e] at g
    exact Nat.le_trans upper g
  intro h a b dec ok
  have e : mix a b (fun _ => False) = a := by funext x; simp [mix]
  have start : Ext p (earlier a) := by rw [← e]; exact ok _
  exact Nat.le_trans (score xs nd full dec ok) (h a start _)

end
end LinearMatroid.FrontExact
