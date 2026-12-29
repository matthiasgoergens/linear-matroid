import LinearMatroid.Noisy

/-! Nominations after removing a common set, and the loss incurred
when short deletion witnesses overlap. -/
namespace LinearMatroid.MixedFreedom
open LocalOrder Noisy
variable {α : Type}

/-- A row lowers rank when removed from the surviving ground and
is minimal with this property. -/
structure Row (M : Rank α) (A B : Mask α) : Prop where
  inside : Sub B A
  loss : M.r (fun i => A i ∧ ¬ B i) < M.r A
  minimal : ∀ i, B i →
    M.r (add i (fun j => A j ∧ ¬ B j)) = M.r A

/-- The cheapest row member wins after suspension. -/
theorem nominate (M : Rank α) (A B : Mask α) (x : α) (t : List α)
    (row : Row M A B) (mem : B x) (first : ∀ y ∈ t, ¬ B y) :
    pick M (fun _ => False) A x t := by
  refine ⟨row.inside x mem, Rank.smaller (B := fun i => A i ∧ ¬ B i) ?_ ?_⟩
  · rintro y (h|⟨hy,ha⟩)
    · exact False.elim h
    · exact ⟨ha,first y hy⟩
  · rw [row.minimal x mem]
    exact row.loss

/-- Different nominations may use different rows. -/
theorem restoration (M : Rank α) (H W : Mask α) (xs : List α)
    (cert : ∀ x t, (∃ a, xs = a ++ x::t) → W x →
      ∃ B, Row M (fun i => True ∧ ¬ H i) B ∧ B x ∧ ∀ y ∈ t, ¬ B y) :
    mistakes W (pick M (fun _ => False) (fun _ => True)) xs ≤ sizeOfMask H xs := by
  apply suspended
  intro x t pos hx
  obtain ⟨B,r,h,f⟩ := cert x t pos hx
  exact nominate M _ B x t r h f

/-- The best score z bounds the size of each maximal packing p
in terms of the earlier suspended mass h and forest allowance b. -/
theorem packing (z s h b p hits err : Nat)
    (many : p ≤ hits + b) (few : err ≤ h + s*b)
    (best : hits ≤ z + 96*err) :
    p ≤ z + 96*h + (1+96*s)*b := by
  have := Nat.mul_le_mul_left 96 few
  grind

theorem rounds (h p : Nat → Nat) (s b z d : Nat)
    (start : h 0 = 0)
    (grow : ∀ i, i < d → h (i+1) ≤ h i + s*p i)
    (cap : ∀ i, i < d → p i ≤ z + 96*h i + (1+96*s)*b) :
    96*h d + (z + (1+96*s)*b) ≤ (1+96*s)^d * (z + (1+96*s)*b) := by
  induction d with
  | zero => simp [start]
  | succ d ih =>
    specialize ih (fun i e => grow i (by omega)) (fun i e => cap i (by omega))
    have a := Nat.mul_le_mul_left 96 (grow d (by omega))
    have c := Nat.mul_le_mul_left (96*s) (cap d (by omega))
    have u := Nat.mul_le_mul_left (1+96*s) ih
    rw [Nat.pow_succ]
    grind

end LinearMatroid.MixedFreedom
