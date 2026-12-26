import LinearMatroid.PivotCover

/-! Removing one row from a greedy scan of a bipartite graph. -/
namespace LinearMatroid.MaskCover
open Classical PivotCover
variable {α : Type} (adj : α → α → Prop) (row : α → Prop)

def Dom (s t : α → Prop) := ∀ v, if row v then t v → s v else s v → t v

theorem guard (bi : ∀ x y, adj x y → (row x ↔ ¬ row y))
    {s t : α → Prop} (d : Dom row s t) (x : α) :
    Dom row (step adj s x) (step adj t x) := by
  intro y
  have a := d x
  have b := d y
  unfold step
  by_cases e : adj x y
  · have := bi x y e
    grind
  · grind

/-- More available rows and fewer available keys can only decrease
the set of kept keys. -/
theorem fewer (bi : ∀ x y, adj x y → (row x ↔ ¬ row y))
    {s t : α → Prop} (d : Dom row s t) (xs : List α) (y : α) (key : ¬ row y)
    (mem : y ∈ kept adj s xs) : y ∈ kept adj t xs := by
  induction xs generalizing s t with
  | nil => exact mem
  | cons x xs ih =>
    have m := ih (guard adj row bi d x)
    have b := d y
    rw [kept] at mem ⊢
    split at mem
    · rcases List.mem_cons.mp mem with rfl|h
      · grind
      · split <;> simp [m h]
    · split <;> simp [m mem]

/-- If a vertex never retires another vertex, deleting it from the
initial live set does not affect any other membership. -/
theorem idle (z : α) (s t : α → Prop) (off : ¬ t z)
    (same : ∀ y, y ≠ z → (s y ↔ t y)) (xs : List α)
    (quiet : ∀ y, ¬ kills adj s z y xs)
    (y : α) (ne : y ≠ z) : y ∈ kept adj t xs → y ∈ kept adj s xs := by
  induction xs generalizing s t with
  | nil => exact id
  | cons x xs ih =>
    have eq : ∀ v, v ≠ z → (step adj s x v ↔ step adj t x v) := by
      intro v n
      have := same v n
      by_cases e : x = z
      · subst x
        have q : ¬ (s z ∧ s v ∧ adj z v) := fun h => quiet v (.inl ⟨rfl,h⟩)
        unfold step
        grind
      · have := same x e
        unfold step
        grind
    have a := ih _ _ (fun h => off h.1) eq (fun v k => quiet v (.inr k))
    have := same y ne
    rw [kept,kept]
    grind

/-- A disabled row can have its mask resampled without changing
the counterfactual retained set. -/
theorem blind (z : α) (b : α → α → Prop)
    (same : ∀ x y, x ≠ z → y ≠ z → (adj x y ↔ b x y))
    (s : α → Prop) (off : ¬ s z) (xs : List α) :
    kept adj s xs = kept b s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have eq : step adj s x = step b s x := by
      funext y
      unfold step
      by_cases h : x = z ∨ y = z
      · grind
      · have := same x y (by grind) (by grind)
        grind
    rw [kept,kept,eq,ih _ (fun h => off h.1)]

/-- A hit on a key retained with the row disabled implies a
victim event in at least one direction in the actual scan. -/
theorem contact (sym : ∀ x y, adj x y → adj y x) (irr : ∀ x, ¬ adj x x)
    (xs : List α) (z y : α) (m : z ∈ xs) (edge : adj z y)
    (h : y ∈ kept adj (fun v => v ≠ z) xs) :
    (∃ x, kills adj (fun _ => True) x z xs) ∨
    (∃ x, kills adj (fun _ => True) z x xs) := by
  by_cases a : z ∈ kept adj (fun _ => True) xs
  · right
    apply Classical.byContradiction
    intro no
    have k := idle adj z (fun _ => True) (fun v => v ≠ z) (by simp)
      (by simp) xs (fun v hv => no ⟨v,hv⟩) y (fun e => irr z (e ▸ edge)) h
    exact independent adj sym irr _ _ z y a k edge
  · exact .inl (removed adj _ _ xs trivial m a)

end LinearMatroid.MaskCover

namespace LinearMatroid.MaskCover
open Classical PivotCover
variable {α : Type}

/-- Couple a fresh hit to contact on exchanging the two independent
row masks. Neither mask is required to be a product distribution. -/
theorem resample (a b : α → α → Prop) (row : α → Prop)
    (bi : ∀ x y, a x y → (row x ↔ ¬ row y))
    (sym : ∀ x y, b x y → b y x) (irr : ∀ x, ¬ b x x)
    (z : α) (rz : row z)
    (same : ∀ x y, x ≠ z → y ≠ z → (a x y ↔ b x y))
    (xs : List α) (m : z ∈ xs) (y : α) (key : ¬ row y)
    (keptKey : y ∈ kept a (fun _ => True) xs) (hit : b z y) :
    (∃ x, kills b (fun _ => True) x z xs) ∨
    (∃ x, kills b (fun _ => True) z x xs) := by
  have d : Dom row (fun _ => True) (fun v => v ≠ z) := by
    intro v
    split <;> grind
  have liveKey := fewer a row bi d xs y key keptKey
  rw [blind a z b same _ (by simp)] at liveKey
  exact contact b sym irr xs z y m hit liveKey

theorem incident (a : α → α → Prop) (s : α → Prop) (x y : α) (xs : List α)
    (k : kills a s x y xs) : a x y := by
  induction xs generalizing s with
  | nil => contradiction
  | cons z zs ih =>
    rcases k with h|h
    · exact h.2.2.2
    · exact ih _ h

/-- Summed masses in units of 1/j. Fresh tests hitting only a
hidden set are charged to incident events on its keys. -/
theorem payment (fresh killed kills mass j : Nat)
    (couple : fresh ≤ killed + kills)
    (incoming : killed ≤ j * mass) (outgoing : kills ≤ mass) :
    fresh ≤ (j+1)*mass := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem objective (residual paid optimum j : Nat)
    (bound : residual ≤ (j+1)*paid) (dual : paid ≤ optimum) :
    j*paid + residual ≤ (2*j+1)*optimum := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ dual)
  rw [Nat.add_mul] at bound ⊢
  simp only [Nat.one_mul,Nat.mul_assoc] at *
  omega

end LinearMatroid.MaskCover
