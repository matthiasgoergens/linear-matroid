import LinearMatroid.InversionMatch

/-! Compare predicted classifications over a whole price region.
Orders break price ties arbitrarily. -/
namespace LinearMatroid.PriceRegions
open Classical InversionMatch
noncomputable section
variable {α : Type}

def respects (p : Order α) (a : α → Nat) :=
  ∀ x y, p.pos x < p.pos y → a x ≤ a y

def region (a b : α → Nat) (x : α) := b x < a x

def inside (A U : Mask α) (x : α) := A x ∧ U x

def card (xs : List α) (A : Mask α) :=
  (xs.filter (fun x => decide (A x))).length

/-- The rectangular rank matching maps every winner on the dearer
side to another winner on that same side. -/
theorem transport {M : Rank α} {p q : Order α} {a b : α → Nat}
    (pa : respects p a) (qb : respects q b) {x y : α}
    (h : dot M p q x y) (u : region a b x) :
    inside (win M q) (region a b) y := by
  refine ⟨source (transpose h),?_⟩
  by_cases eq : x = y
  · exact eq ▸ u
  have := pa x y (direction (transpose h) (Ne.symm eq))
  have := qb y x (direction h eq)
  unfold region at *
  omega

theorem demand (M : Rank α) (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    {p q : Order α} {a b : α → Nat} (pa : respects p a) (qb : respects q b) :
    card xs (inside (win M p) (region a b)) ≤ card xs (inside (win M q) (region a b)) := by
  let l := xs.filter (fun x => decide (inside (win M p) (region a b) x))
  have mem (x : α) (hx : x ∈ l) : inside (win M p) (region a b) x :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have ex (x : α) : ∃ y, x ∈ l → dot M p q x y := by
    by_cases hx : x ∈ l
    · obtain ⟨y, h⟩ := existsDot (mem x hx).1 q
      exact ⟨y, fun _ => h⟩
    exact ⟨x, fun h => False.elim (hx h)⟩
  let f x := choose (ex x)
  have hit (x : α) (hx : x ∈ l) : dot M p q x (f x) := choose_spec (ex x) hx
  have distinct : (l.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    have un : l.Nodup := nd.filter _
    apply List.Pairwise.imp_of_mem _ un
    intro x y hx hy ne eq
    have e : f x = f y := eq
    have t := transpose (hit x hx)
    rw [e] at t
    exact ne (unique t (transpose (hit y hy)))
  unfold card
  change l.length ≤ _
  rw [← List.length_map (f := f)]
  apply distinct.length_le_of_subset
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact List.mem_filter.mpr ⟨full _, decide_eq_true (transport pa qb (hit x hx) (mem x hx).2)⟩

def classify (w a : α → Nat) (x : α) := w x ≤ a x

def err (A B : Mask α) (x : α) := ¬ (A x ↔ B x)

theorem accounting (xs : List α) (w a b : α → Nat) :
    card xs (err (classify w a) (classify w b)) +
      card xs (inside (classify w b) (region a b)) +
      card xs (inside (classify w a) (region b a)) =
    card xs (inside (classify w a) (region a b)) +
      card xs (inside (classify w b) (region b a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [card,List.filter_cons,err,classify,inside,region] at *
    by_cases h : a x < b x <;> by_cases g : b x < a x <;>
      by_cases ha : w x ≤ a x <;> by_cases hb : w x ≤ b x <;>
      simp [ha,hb,h,g] <;> omega

theorem stability (M : Rank α) (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    {p q : Order α} {a b : α → Nat} (pa : respects p a) (qb : respects q b)
    (w : α → Nat) (s t u v : Nat)
    (ha : card xs (inside (classify w a) (region a b)) ≤
      card xs (inside (win M p) (region a b)) + s)
    (hb : card xs (inside (win M q) (region a b)) ≤
      card xs (inside (classify w b) (region a b)) + t)
    (hc : card xs (inside (classify w b) (region b a)) ≤
      card xs (inside (win M q) (region b a)) + u)
    (hd : card xs (inside (win M p) (region b a)) ≤
      card xs (inside (classify w a) (region b a)) + v) :
    card xs (err (classify w a) (classify w b)) ≤ s+t+u+v := by
  have := demand M xs nd full pa qb
  have := demand M xs nd full qb pa
  have := accounting xs w a b
  omega

/-- Joint empirical deviation and fit on a single region. The penalty
for the selected model cancels, leaving only the comparator budget. -/
theorem charge (h observed basis Bi Bj z delta residual : Nat)
    (low : h ≤ observed + Bi + Bj + z)
    (high : observed ≤ h + Bi + Bj + z)
    (fitLow : observed ≤ basis + residual + Bj)
    (fitHigh : basis ≤ observed + residual + Bj)
    (chosen : Bi + residual ≤ 2*Bj + z + delta) :
    h ≤ basis + (4*Bj + 2*z + delta) ∧
    basis ≤ h + (4*Bj + 2*z + delta) := by omega

/-- The true classifier can be represented on the sample by rounding
each cut down to the last included sample label. -/
theorem rounded (w t : α → Nat) (S : Mask α) (p : α → Nat)
    (low : ∀ x, p x ≤ t x)
    (maximal : ∀ x y, S y → w y ≤ t x → w y ≤ p x) :
    ∀ x, S x → (classify w p x ↔ classify w t x) := by
  intro x hx
  exact ⟨fun h => Nat.le_trans h (low x), maximal x x hx⟩

end
end LinearMatroid.PriceRegions
