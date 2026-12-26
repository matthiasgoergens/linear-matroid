import LinearMatroid.JumpHistogram

/-! Adaptive choice lists and their comparison components. -/
namespace LinearMatroid.ShrinkingScan
variable {α σ : Type}

structure Rule (α σ : Type) where
  live : σ → α → Prop
  step : σ → α → σ
  shrink : ∀ {s x y}, live s x → live (step s x) y → live s y ∧ y ≠ x

variable (R : Rule α σ)

/-- A complete run with larger ranks preferred. -/
inductive Run (r : α → Nat) : σ → List α → Prop
  | stop {s} : (∀ x, ¬ R.live s x) → Run r s []
  | pick {s x xs} : R.live s x → (∀ y, R.live s y → y ≠ x → r y < r x) →
      Run r (R.step s x) xs → Run r s (x :: xs)

variable {R} {s : σ} {r q : α → Nat} {a b : List α}

theorem initial (h : Run R r s a) : ∀ y ∈ a, R.live s y := by
  induction h with
  | stop => simp
  | pick l _ _ ih =>
    intro y m
    rcases List.mem_cons.mp m with e | m
    · exact e.symm ▸ l
    · exact (R.shrink l (ih y m)).1

theorem uniqueKeys (h : Run R r s a) : a.Nodup := by
  induction h with
  | stop => exact .nil
  | pick l _ tail ih =>
    exact List.nodup_cons.mpr ⟨fun m => (R.shrink l (initial tail _ m)).2 rfl, ih⟩

theorem firstDifference (h : Run R r s a) (k : Run R q s b) :
    JumpHistogram.Wins r a b := by
  induction h generalizing b with
  | stop empty =>
    cases k with
    | stop => exact .done
    | pick l => exact (empty _ l).elim
  | @pick s x xs l best _ ih =>
    cases k with
    | stop empty => exact (empty _ l).elim
    | @pick _ y ys live _ tail =>
      by_cases e : y = x
      · subst y
        exact .same (ih tail)
      · refine .diff (best y live e) ?_
        intro z m
        by_cases eq : z = x
        · exact .inl eq
        · exact .inr (best z (R.shrink live (initial tail z m)).1 eq)

/-- Trace arcs hold from a choice to every other live option. -/
def Arc (R : Rule α σ) (s : σ) : List α → α → α → Prop
  | [], _, _ => False
  | x :: xs, y, z =>
    (y = x ∧ z ≠ x ∧ R.live s z) ∨ Arc R (R.step s x) xs y z

theorem arcLive (h : Run R r s a) {y z : α} (p : Arc R s a y z) :
    R.live s y ∧ R.live s z := by
  induction h with
  | stop => exact False.elim p
  | pick l _ _ ih =>
    rw [Arc] at p
    rcases p with ⟨rfl,_,v⟩ | p
    · exact ⟨l,v⟩
    · exact ⟨(R.shrink l (ih p).1).1,(R.shrink l (ih p).2).1⟩

/-- When D comes next, its live part is a star in the hidden trace. -/
theorem star (h : Run R r s a) (D : α → Prop)
    (early : ∀ x y, R.live s x → R.live s y → D x → ¬ D y → r y < r x)
    (nonempty : ∃ x, D x ∧ R.live s x) :
    ∃ x, D x ∧ R.live s x ∧ ∀ y, D y → R.live s y → y ≠ x → Arc R s a x y := by
  obtain ⟨z,d,v⟩ := nonempty
  cases h with
  | stop empty => exact (empty z v).elim
  | @pick _ x _ l best _ =>
    have dx : D x := by
      apply Classical.byContradiction
      intro n
      have ne : z ≠ x := fun e => n (e ▸ d)
      have := best z v ne
      have := early z x v l d n
      omega
    exact ⟨x,dx,l,fun y _ m ne => by rw [Arc]; exact .inl ⟨rfl,ne,m⟩⟩

end LinearMatroid.ShrinkingScan
