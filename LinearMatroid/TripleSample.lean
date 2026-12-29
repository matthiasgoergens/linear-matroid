import LinearMatroid.TripleTrim

/-! A matching through one middle gives triangular constraints on
independently sampled endpoints. Round the forced cut to a short menu. -/
namespace LinearMatroid.TripleSample

theorem cross {x z : Nat → Nat} {r : Nat}
    (ordered : ∀ i j, i ≤ j → j < r → x i ≤ x j)
    (active : ∀ i, i < r → z i ≤ x i)
    (i j : Nat) (ij : i ≤ j) (jr : j < r) : z i ≤ x j :=
  Nat.le_trans (active i (by omega)) (ordered i j ij jr)

variable {X Z A K : Mask Nat} {r : Nat}

/-- Positions are numbered from zero. Take the prefix ending at the
last sampled unpaid row, using an empty prefix if none exists. -/
theorem cut (paid : ∀ i j, i ≤ j → j < r → Z i → X j → K i ∨ A j) :
    ∃ k, k ≤ r ∧ (∀ i, i < k → Z i → K i) ∧
      (∀ j, k ≤ j → j < r → X j → A j) := by
  induction r with
  | zero => exact ⟨0,by omega,by intros; omega,by intros; omega⟩
  | succ r ih =>
    by_cases h : X r ∧ ¬ A r
    · refine ⟨r+1,by omega,?_,by intros; omega⟩
      intro i l z
      exact (paid i r (by omega) (by omega) z h.1).resolve_right h.2
    obtain ⟨k,a,b,c⟩ := ih (fun i j l u => paid i j l (by omega))
    refine ⟨k,by omega,b,?_⟩
    intro j l u x
    by_cases e : j = r
    · subst j; exact Classical.byContradiction (fun n => h ⟨x,n⟩)
    exact c j l (by omega) x

private theorem interval (d q k : Nat) (le : k ≤ d*q) :
    ∃ j, j ≤ d ∧ j*q ≤ k ∧ k ≤ (j+1)*q := by
  induction d with
  | zero => simp at le; exact ⟨0,by omega,by simp [le],by simp [le]⟩
  | succ d ih =>
    by_cases h : k ≤ d*q
    · obtain ⟨j,l,u,v⟩ := ih h
      exact ⟨j,by omega,u,v⟩
    exact ⟨d,by omega,by omega,le⟩

/-- For each possible j the two charged sets are fixed before sampling.
Together their size is at least r-q. -/
theorem grid (d q : Nat) (big : r ≤ d*q)
    (paid : ∀ i j, i ≤ j → j < r → Z i → X j → K i ∨ A j) :
    ∃ j, j ≤ d ∧ j*q ≤ r ∧
      r ≤ j*q + (r - (j+1)*q) + q ∧
      (∀ i, i < j*q → Z i → K i) ∧
      (∀ i, (j+1)*q ≤ i → i < r → X i → A i) := by
  obtain ⟨k,l,u,v⟩ := cut paid
  obtain ⟨j,a,b,c⟩ := interval d q k (by omega)
  refine ⟨j,a,by omega,?_,fun i h => u i (by omega),fun i h => v i (by omega)⟩
  rw [Nat.succ_mul]
  omega

/-- Each sampled path consumes either a benchmark middle or a
marked endpoint. Charge only its unmarked endpoints on return. -/
theorem bill (paths : List (Bool × Bool × Bool))
    (hit : ∀ t ∈ paths, t.1 || t.2.1 || t.2.2) :
    (paths.filter (fun t => !t.1)).length +
      (paths.filter (fun t => !t.2.2)).length ≤
    (paths.filter (fun t => t.1)).length +
      2*(paths.filter (fun t => t.2.1)).length +
      (paths.filter (fun t => t.2.2)).length := by
  induction paths with
  | nil => simp
  | cons t ts ih =>
    specialize ih (fun u h => hit u (by simp [h]))
    have h := hit t (by simp)
    obtain ⟨a,b,c⟩ := t
    cases a <;> cases b <;> cases c <;> simp at h ⊢ <;> omega

end LinearMatroid.TripleSample
