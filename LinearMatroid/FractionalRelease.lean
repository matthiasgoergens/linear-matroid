import LinearMatroid.ShortRelease

/-! Fractional covers of release events, allowing pointwise unpaid mass. -/
namespace LinearMatroid.FractionalRelease
open Classical ReleaseTail ShortRelease
noncomputable section
variable {α : Type}

def charge (f : Mask α → Prop) (w : α → Rat) (D : List α) (T : Mask α) :=
  (D.map fun i => w i * (@ite Rat (T i ∧ f T) (propDecidable _) 1 0)).sum

theorem scaleMean (p a : Rat) (u : Mask α → Rat) (xs : List α) (S : Mask α) :
    mean p (fun T => a * u T) xs S = a * mean p u xs S := by
  induction xs generalizing S with
  | nil => rfl
  | cons i xs ih => simp only [mean,ih,avg]; grind

theorem bound (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f g : Mask α → Prop) (w : α → Rat) (pos : ∀ i, 0 ≤ w i)
    (D xs : List α) (nd : xs.Nodup)
    (lift : ∀ i ∈ D, ∀ T, f (add i T) → g T ∧ g (add i T)) :
    mean p (charge f w D) xs (fun _ => False) ≤
      (D.map w).sum * (p * prob p g xs (fun _ => False)) := by
  induction D with
  | nil =>
    have zero (S : Mask α) : mean p (fun _ => 0) xs S = 0 := by
      induction xs generalizing S with
      | nil => rfl
      | cons i xs ih =>
        have h := (List.nodup_cons.mp nd).2
        rw [mean,ih h,ih h]; unfold avg; grind
    unfold charge
    simp [zero]
  | cons i D ih =>
    have a := coin p lo hi f g i (lift i (by simp)) xs nd
      (fun _ => False) (fun h => h)
    have b := ih (fun j hj => lift j (by simp [hj]))
    have c := Rat.mul_nonneg (pos i) (show 0 ≤ p * prob p g xs (fun _ => False) - prob p (fun T => T i ∧ f T) xs (fun _ => False) by grind)
    unfold charge at *
    simp only [List.map_cons,List.sum_cons,linear,scaleMean]
    unfold prob at *
    have combine (x y z a b : Rat) (h : 0 ≤ x * (z - y)) (u : a ≤ b) :
        x*y+a ≤ x*z+b := by grind
    rw [Rat.add_mul]
    exact combine _ _ _ _ _ c b

theorem amplify (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f g : Mask α → Prop) (w : α → Rat) (pos : ∀ i, 0 ≤ w i)
    (D xs : List α) (nd : xs.Nodup)
    (lift : ∀ i ∈ D, ∀ T, f (add i T) → g T ∧ g (add i T))
    (loss : Mask α → Rat)
    (cover : ∀ T, (if f T then (1:Rat) else 0) ≤ charge f w D T + loss T) :
    prob p f xs (fun _ => False) ≤
      (D.map w).sum * (p * prob p g xs (fun _ => False)) +
      mean p loss xs (fun _ => False) := by
  have a := bound p lo hi f g w pos D xs nd lift
  have b (S : Mask α) : prob p f xs S ≤
      mean p (fun T => charge f w D T + loss T) xs S := by
    clear a nd
    induction xs generalizing S with
    | nil => exact cover S
    | cons i xs ih => exact avgLe lo hi (ih S) (ih (add i S))
  specialize b (fun _ => False)
  rw [linear] at b
  grind

theorem pair (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f g : Mask α → Prop) (i j : α) (ne : i ≠ j)
    (xs : List α) (nd : xs.Nodup)
    (lift : ∀ T, f (add i (add j T)) → g T ∧ g (add j T)) :
    prob p (fun T => T i ∧ T j ∧ f T) xs (fun _ => False) ≤
      p * (p * prob p g xs (fun _ => False)) := by
  let h := fun T => f (add i T)
  have a := coin p lo hi (fun T => T j ∧ f T) (fun T => T j ∧ h T) i
    (by
      intro T ht
      have e : add i (add i T) = add i T := by funext x; simp [add]
      have u : T j := ht.1.resolve_left ne.symm
      exact ⟨⟨u,ht.2⟩,ht.1,by unfold h; rw [e]; exact ht.2⟩)
    xs nd (fun _ => False) (fun h => h)
  have b := coin p lo hi h g j lift xs nd (fun _ => False) (fun h => h)
  apply Rat.le_trans a
  have c := Rat.mul_nonneg lo (show 0 ≤ p * prob p g xs (fun _ => False) -
      prob p (fun T => T j ∧ h T) xs (fun _ => False) by grind)
  grind

end
end LinearMatroid.FractionalRelease
