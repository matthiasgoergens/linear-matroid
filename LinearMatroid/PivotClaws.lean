import LinearMatroid.PivotScreen
import LinearMatroid.PivotTriples

/-! Lifting a rejected witness, finding a new contact and
preserving distinct original contacts by freezing their destinations. -/
namespace LinearMatroid.PivotClaws
open Classical ChangedPivots PivotTriples
variable {α : Type}

/-- In the full dual let B be the coordinate basis minus the new
column y. In the lifted fundamental circuit, y is spanned by
the other coordinates and a list of witnesses. -/
theorem touches (M : Rank α) (B : Mask α) (y : α) (w : List α)
    (essential : M.r B < M.r (add y B))
    (circuit : M.r (add y (joinList B w)) ≤ M.r (joinList B w)) :
    ∃ x ∈ w, M.r B < M.r (add x B) :=
  spanHit M B B w y (fun _ h => h) circuit essential

/-- A minimum different from the rejected witness must be a hidden
coordinate, cheaper than every witness in the circuit. -/
theorem outside (price : α → Nat) (D W H : α → Prop) (x y : α)
    (mem : D y) (start : D x) (miss : y ≠ x)
    (best : ∀ i, D i → i ≠ y → price y < price i)
    (order : ∀ i, D i → i ≠ x → ¬ H i → price x < price i)
    (apart : ∀ i, W i → ¬ H i) :
    H y ∧ ∀ i, D i → W i → price y < price i := by
  have lo := best x start (Ne.symm miss)
  have fresh : H y := by
    apply Classical.byContradiction
    intro h
    have := order y mem miss h
    omega
  exact ⟨fresh,fun i d w => best i d (fun e => apart i w (e.symm ▸ fresh))⟩

/-- Redirection never changes an already frozen destination. -/
theorem freeze (F : α → Prop) (x y : α) (next : Option α)
    (keep : F x) (pivot : ¬ F y) :
    move y next (some x) = some x := by
  unfold move
  grind

theorem freshOrigin (D : α → Option α) (F : α → Prop)
    (used : α → Prop) (locked : ∀ i, used i → ∃ x, F x ∧ D i = some x)
    (j y : α) (new : ¬ F y) (hit : D j = some y) : ¬ used j := by
  intro h
  obtain ⟨x,hx,e⟩ := locked j h
  grind

/-- Each successful pair settles one. Remaining witnesses are
screened, grouped into triples on marked keys, or already retired. -/
theorem shrink (a k p s f t screened loose next q : Nat)
    (size : 2*p+s ≤ a+k) (singles : s ≤ k) (failed : f ≤ p)
    (groups : f ≤ screened + 3*t + loose) (keys : loose ≤ 2*q*k)
    (removed : next + p + t + screened ≤ 2*p + s + f + k) :
    6*next ≤ 5*a + 12*k + 4*q*k := by
  simp only [Nat.mul_assoc] at *
  omega

theorem charge (a k u r q : Nat) (half : 6*u ≤ 5*a + 12*k + 4*q*k)
    (drop : 8*r ≤ 7*k) :
    a + k + (6*u + (104+32*q)*r) ≤ 6*a + (104+32*q)*k := by
  have h := Nat.mul_le_mul_left q drop
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm q 8, Nat.mul_left_comm q 7] at h
  omega

theorem pivotBudget (planned frozen actual k : Nat)
    (many : k ≤ 4*planned) (remain : planned ≤ actual + frozen) :
    k ≤ 8*frozen ∨ 8*(k-actual) ≤ 7*k := by omega

end LinearMatroid.PivotClaws
