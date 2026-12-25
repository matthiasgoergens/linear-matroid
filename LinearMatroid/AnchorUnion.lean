import LinearMatroid.AnchorRounds

/-! A single independently legal batch controls unions of arbitrary arity. -/
namespace LinearMatroid.AnchorUnion
open AnchorRounds ChainRange RangeUnion Classical
noncomputable section
variable {α : Type}

def covered (L : List (Mask α × Nat)) : Mask α :=
  fun x => ∃ z ∈ L, z.1 x

def bill (L : List (Mask α × Nat)) := (L.map Prod.snd).sum

private theorem delta {u v : Rel α} (M : Rank α) (xs : List α)
    (A T : Mask α) (sub : Sub A T) (inc : only M u v A) :
    count M v T xs + count M u A xs ≤ count M u T xs + count M v A xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := sub x
    have := inc x
    simp only [count,sizeOfMask,tally] at ih ⊢
    grind

theorem oneBatch (M : Rank α) (p : Rel α) (xs : List α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (a b : α → Nat)
    (early : ∀ x, b x ≤ a x) (ok : ∀ S, Ext p (earlier (mix a b S)))
    (L : List (Mask α × Nat)) (cost : ∀ z ∈ L, span M p xs z.1 z.2) :
    let T := covered L
    count M (earlier b) T xs ≤ count M (earlier a) T xs + bill L ∧
    count M (earlier a) T xs ≤ count M (earlier b) T xs + bill L := by
  let T := covered L
  let u := fun S => earlier (mix a b S)
  let f := fun S => count M (u S) T xs
  have move {S U A : Mask α} (sub : Sub S U) (which : ∀ x, U x → ¬S x → A x) :
      only M (u S) (u U) A := by
    intro x n w
    refine Rank.smaller ?_ w
    intro y r
    have := which x
    have := sub y
    have := sub x
    have := early y
    unfold u earlier mix at *
    grind
  have addRows (l : List (Mask α × Nat)) (inL : ∀ z ∈ l, z ∈ L) (S : Mask α) :
      f (fun x => S x ∨ covered l x) ≤ f S + bill l ∧
      f S ≤ f (fun x => S x ∨ covered l x) := by
    induction l with
    | nil =>
      simp [covered,bill]
    | cons z l ih =>
      specialize ih (fun y h => inL y (by simp [h]))
      let V : Mask α := fun x => S x ∨ covered l x
      let U : Mask α := fun x => S x ∨ covered (z::l) x
      have zL := inL z (by simp)
      have sz : Sub z.1 T := fun x h => ⟨z,zL,h⟩
      have sub : Sub V U := by
        intro x h
        simp [V,U,covered] at h ⊢
        grind
      have localOnly : only M (u V) (u U) z.1 := by
        apply move sub
        intro x
        simp [V,U,covered]
        grind
      have up := delta M xs z.1 T sz localOnly
      have dn := delta M xs T allItems (fun _ _ => trivial)
        (u := u V) (v := u U) (fun x n => localOnly x (fun w => n (sz x w)))
      have eq : count M (u U) allItems xs = count M (u V) allItems xs :=
        (total M (ok U) nd full).trans (total M (ok V) nd full).symm
      have pay := cost z zL (u U) (u V) (ok U) (ok V)
      change f V ≤ _ ∧ _ ≤ f V at ih
      change f U ≤ _ ∧ _ ≤ f U
      unfold f at *
      simp only [bill,List.map_cons,List.sum_cons] at *
      omega
  let O : Mask α := fun x => ¬T x
  let E : Mask α := fun _ => False
  have before := addRows L (fun _ h => h) E
  have after := addRows L (fun _ h => h) O
  rw [show (fun x => E x ∨ covered L x) = T by funext x; simp [T,E]] at before
  rw [show (fun x => O x ∨ covered L x) = allItems by
    funext x; simp [O,T,allItems]; exact Classical.em _ |>.symm] at after
  have loss (S U : Mask α) (sub : Sub S U) (same : ∀ x, T x → U x → S x) :
      f U ≤ f S := by
    have w : only M (u S) (u U) O :=
      move sub (fun x h n t => n (same x t h))
    unfold f
    generalize xs = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have := w x
      simp only [count,sizeOfMask,tally,O] at ih this ⊢
      grind
  have := loss T allItems (fun _ _ => trivial) (fun _ h _ => h)
  have direct (l : List (Mask α × Nat)) (incl : ∀ z ∈ l, z ∈ L) :
      count M (u E) (covered l) xs ≤ count M (u O) (covered l) xs + bill l := by
    induction l with
    | nil => simp [bill,count,covered]
    | cons z l ih =>
      specialize ih (fun y h => incl y (by simp [h]))
      have w : only M (u E) (u O) O := move (fun _ h => False.elim h) (fun _ h _ => h)
      have hz := incl z (by simp)
      have pay := cost z hz (u E) (u O) (ok E) (ok O)
      have aux (ys : List α) :
          count M (u E) (covered (z::l)) ys + count M (u O) (covered l) ys + count M (u O) z.1 ys ≤
          count M (u O) (covered (z::l)) ys + count M (u E) (covered l) ys + count M (u E) z.1 ys := by
        induction ys with
        | nil => exact Nat.le_refl _
        | cons x ys hy =>
          have h : z.1 x → win M (u O) x → win M (u E) x :=
            fun a => w x (fun n => n ⟨z,hz,a⟩)
          have eq : covered (z::l) x ↔ z.1 x ∨ covered l x := by simp [covered]
          simp only [count,sizeOfMask,tally] at hy ⊢
          grind
      specialize aux xs
      simp only [bill,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have low : f E ≤ f O + bill L := direct L (fun _ h => h)
  have done : f allItems ≤ f E + bill L ∧ f E ≤ f allItems + bill L := by omega
  unfold f u at done
  rw [show mix a b allItems = b by funext x; simp [mix,allItems],
      show mix a b E = a by funext x; simp [mix,E]] at done
  exact done
end
end LinearMatroid.AnchorUnion
