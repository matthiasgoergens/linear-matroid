import Std

namespace LinearMatroid.SpectralDrift

private theorem sums {α : Type} (xs : List α) (f : α → Rat)
    (pos : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ (xs.map f).sum ∧
    (xs.map (fun x => f x * f x)).sum ≤ (xs.map f).sum * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := pos a (by simp)
    obtain ⟨lo, hi⟩ := ih (fun x hx => pos x (by simp [hx]))
    have cross := Rat.mul_nonneg h lo
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The increments of monotone ramps have a common sign. Swap the
arguments first if necessary. No bound on the number of ramps enters. -/
theorem drift (xs : List (Rat × Rat)) (ordered : ∀ x ∈ xs, x.2 ≤ x.1) :
    (xs.map (fun x => (x.1-x.2)*(x.1-x.2))).sum ≤
    ((xs.map Prod.fst).sum - (xs.map Prod.snd).sum) *
    ((xs.map Prod.fst).sum - (xs.map Prod.snd).sum) := by
  have diff : (xs.map (fun x => x.1-x.2)).sum =
      (xs.map Prod.fst).sum - (xs.map Prod.snd).sum := by
    clear ordered
    induction xs with
    | nil => simp <;> grind
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      grind
  rw [← diff]
  exact (sums xs (fun x => x.1-x.2) (fun x hx => by have := ordered x hx; grind)).2

/-- Upper bound on the energy of a nonnegative ramp decomposition. -/
theorem energy (xs : List Rat) (pos : ∀ x ∈ xs, 0 ≤ x) :
    (xs.map (fun x => x*x)).sum ≤ xs.sum * xs.sum := by
  simpa using (sums xs id pos).2

/-- One ramp containing a quarter of the total gives a sixteenth of
the squared total. -/
theorem capture (xs : List Rat) (m : Rat) (pos : ∀ x ∈ xs, 0 ≤ x)
    (attained : m ∈ xs) (dominates : xs.sum ≤ 4*m) :
    xs.sum * xs.sum / 16 ≤ (xs.map (fun x => x*x)).sum := by
  have lo : 0 ≤ xs.sum := by simpa using (sums xs id pos).1
  have sq := Rat.mul_nonneg (show 0 ≤ 4*m-xs.sum by grind)
    (show 0 ≤ 4*m+xs.sum by grind)
  suffices m*m ≤ (xs.map (fun x => x*x)).sum by grind
  clear dominates lo sq
  induction xs with
  | nil => simp at attained
  | cons a xs ih =>
    have p := pos a (by simp)
    have t : ∀ x ∈ xs, 0 ≤ x := fun x hx => pos x (by simp [hx])
    have pa := Rat.mul_nonneg p p
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp attained with h | h
    · have := (sums xs (fun x => x*x) (fun x hx => Rat.mul_nonneg (t x hx) (t x hx))).1
      grind
    · have := ih t h
      grind

end LinearMatroid.SpectralDrift
