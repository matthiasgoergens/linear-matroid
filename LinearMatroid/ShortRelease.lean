import LinearMatroid.ReleaseTail

/-! One short support suffices to amplify a projected winner. -/
namespace LinearMatroid.ShortRelease
open Classical ReleaseTail
noncomputable section
variable {α : Type}

def prob (p : Rat) (f : Mask α → Prop) (xs : List α) (S : Mask α) :=
  mean p (fun T => if f T then 1 else 0) xs S

theorem scale (p x y : Rat) : avg p (p*x) (p*y) = p * avg p x y := by
  unfold avg; grind

theorem coin (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f g : Mask α → Prop) (i : α)
    (lift : ∀ T, f (add i T) → g T ∧ g (add i T))
    (xs : List α) (nd : xs.Nodup) (S : Mask α) (off : ¬ S i) :
    prob p (fun T => T i ∧ f T) xs S ≤ p * prob p g xs S := by
  induction xs generalizing S with
  | nil =>
    simp [prob,mean,off]
    split <;> grind
  | cons j xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : i = j
    · subst j
      clear ih nd
      induction xs generalizing S with
      | nil =>
        have one : add i S i := Or.inl rfl
        simp only [prob,mean,off,one,false_and,true_and,ite_false,avg]
        by_cases e : f (add i S)
        · rw [ite_eq_left e, ite_eq_left (lift S e).1, ite_eq_left (lift S e).2]; grind
        · rw [ite_eq_right e]
          have a := Rat.mul_nonneg lo (show 0 ≤ 1-p by grind)
          have b := Rat.mul_nonneg lo lo
          split <;> split <;> grind
      | cons j xs inner =>
        simp only [List.mem_cons,not_or] at fresh
        obtain ⟨_,rest⟩ := List.nodup_cons.mp tail
        have a := inner S off rest fresh.2
        have b := inner (add j S) (by simp [add,fresh.1,off]) rest fresh.2
        have mix (a b c d : Rat) : avg p (avg p a b) (avg p c d) =
            avg p (avg p a c) (avg p b d) := by unfold avg; grind
        have swap : add j (add i S) = add i (add j S) := by
          funext x; simp [add,or_left_comm]
        simp only [prob,mean,swap] at a b ⊢
        rw [mix,mix (mean _ (fun T => if g T then 1 else 0) _ S)]
        have := avgLe lo hi a b
        rw [scale] at this
        exact this
    · have a := ih tail S off
      have b := ih tail (add j S) (by simp [add,e,off])
      have := avgLe lo hi a b
      rw [scale] at this
      exact this

theorem unionLe (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f g : Mask α → Prop) (xs : List α) (S : Mask α) :
    prob p (fun T => f T ∨ g T) xs S ≤ prob p f xs S + prob p g xs S := by
  unfold prob
  rw [← linear]
  induction xs generalizing S with
  | nil => simp only [mean]; grind
  | cons i xs ih => exact avgLe lo hi (ih S) (ih (add i S))

theorem amplify (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (f g : Mask α → Prop) (D : List α)
    (lift : ∀ i ∈ D, ∀ T, f (add i T) → g T ∧ g (add i T))
    (xs : List α) (nd : xs.Nodup) :
    prob p (fun T => ∃ i ∈ D, T i ∧ f T) xs (fun _ => False) ≤
      D.length * (p * prob p g xs (fun _ => False)) := by
  induction D with
  | nil =>
    simp [prob]
    suffices h : ∀ S, mean p (fun _ : Mask α => 0) xs S = 0 by
      rw [h]; grind
    intro S
    induction xs generalizing S with
    | nil => rfl
    | cons i xs ih =>
      have u := (List.nodup_cons.mp nd).2
      rw [mean, ih u, ih u]
      unfold avg; grind
  | cons i D ih =>
    have a := coin p lo hi f g i (lift i (by simp)) xs nd
      (fun _ => False) (fun h => h)
    have b := ih (fun j hj => lift j (by simp [hj]))
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left,
      List.length_cons]
    apply Rat.le_trans (unionLe p lo hi _ _ _ _)
    push_cast
    grind

theorem paid (d w c r loss J K δ : Rat)
    (short : r ≤ d*w + K*J*d*loss)
    (cost : 4*d*c ≤ δ) :
    2*r - δ ≤ 2*d*(w-2*c) + 2*K*J*d*loss := by grind

end
end LinearMatroid.ShortRelease
