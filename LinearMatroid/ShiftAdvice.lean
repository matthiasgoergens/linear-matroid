import LinearMatroid.ShiftHeight

/-! Simultaneous skipped signs, biased predictions, and direct-sum accounting. -/
namespace LinearMatroid.ShiftAdvice
open Classical ShiftHeight ShiftPairs
noncomputable section
variable {α ι : Type}

variable (cl : Mask α → Mask α) (B : Mask α)

/-- The scan works from the end. Every sign allowed to vary is redundant
in both orientations before viewing the sign. -/
def Hidden (e f : ι → α) : List ι → Prop
  | [] => True
  | i :: t =>
    let C := cl (fun x => B x ∨ x ∈ (scan cl B e t).map e)
    (e i = f i ∨ (C (e i) ∧ C (f i))) ∧ Hidden e f t

theorem replayMany (e f : ι → α) (t : List ι) (h : Hidden cl B e f t) :
    (scan cl B e t).map e = (scan cl B f t).map f := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    simp only [Hidden] at h
    specialize ih h.2
    simp only [scan,← ih]
    rcases h.1 with same | ⟨a,b⟩
    · rw [same]
      split
      · exact ih
      · simp only [List.map_cons,same,ih]
    · rw [ite_eq_left a,ite_eq_left b,ih]

theorem common (mono : ∀ A D, Sub A D → Sub (cl A) (cl D))
    (ext : ∀ A, Sub A (cl A))
    (e f : ι → α) (t : List ι) (h : Hidden cl B e f t)
    (H : Mask α) (base : Sub B H) (kept : ∀ x ∈ (scan cl B e t).map e, H x) :
    ∀ i ∈ t, cl H (f i) := by
  intro i m
  have v := covers cl B mono ext f t i m
  rw [← replayMany cl B e f t h] at v
  exact mono _ H (fun x hx => hx.elim (base x) (kept x)) _ v

theorem biased (g : Bool × Bool) (p q d : Rat)
    (mass : p+q=1) (left : p-q ≤ d) (right : q-p ≤ d) :
    1 ≤ p * (loss true g : Rat) + q * (loss false g : Rat) + d := by
  rcases g with ⟨x,y⟩
  cases x <;> cases y <;> simp [loss] <;> grind

theorem biasBudget (items : List (Rat × Rat)) (z : Rat)
    (nonneg : ∀ v ∈ items, 0 ≤ v.1) :
    2*z*(items.map (fun v => v.1*v.2)).sum ≤
      z*z*(items.map Prod.fst).sum + (items.map (fun v => v.1*(v.2*v.2))).sum := by
  induction items with
  | nil => simp; grind
  | cons a t ih =>
    specialize ih (fun v m => nonneg v (by simp [m]))
    have sq : 0 ≤ (z-a.2)*(z-a.2) := by
      by_cases h : 0 ≤ z-a.2
      · exact Rat.mul_nonneg h h
      · have hh : 0 ≤ a.2-z := by grind
        have := Rat.mul_nonneg hh hh
        grind
    have := Rat.mul_nonneg (nonneg a (by simp)) sq
    simp only [List.map_cons,List.sum_cons]
    grind

/-- Counts normalised by copies times matching size. Lengths also
divide by the dimension. -/
theorem globalBound (loss hidden q freshQ paid freshLen actualLen delta : Rat)
    (small : delta ≤ 1/128) (accurate : 8*loss ≤ 1)
    (predict : hidden ≤ loss + delta) (query : 1 ≤ 2*(q + hidden))
    (transfer : q ≤ freshQ + delta) (fair : freshQ ≤ 2*paid)
    (keep : paid ≤ 4*freshLen) (back : freshLen ≤ actualLen + delta) :
    1/32 ≤ actualLen := by
  have h : 3 ≤ 64*actualLen + 80*delta := by grind
  grind

/-- Local graph density, normalised by b times r squared. -/
theorem localBound (loss hidden exposed edges delta : Rat)
    (small : delta ≤ 1/128) (accurate : loss ≤ 1/8)
    (predict : hidden ≤ loss + delta) (transfer : 1/4 ≤ exposed + hidden + delta)
    (couple : 4*exposed ≤ 512*edges) :
    1/2048 ≤ edges := by grind

end
end LinearMatroid.ShiftAdvice
