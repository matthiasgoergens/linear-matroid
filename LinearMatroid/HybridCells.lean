import LinearMatroid.WindowSample

/-! A hybrid test for matching after exceptions. See HYBRID_CELLS.md. -/
namespace LinearMatroid.HybridCells
open Classical WindowSample
noncomputable section
variable {α β : Type}

/-- Both positions of the tail precede both positions of the head. -/
theorem separated (p q : α → Nat) (R : Mask β) (row : α → β)
    (x y : α) (h : max (p x) (q x) < min (p y) (q y)) :
    (if R (row x) then q x else p x) < (if R (row y) then q y else p y) := by
  split <;> split <;> omega

/-- On an inversion of the baseline and hybrid orders, if both labels
changed rows' modes as intended, the inversion is genuine. Otherwise
a change of membership outside the switched row costs an error. -/
theorem extract (p q : α → Nat) (R : Mask β) (row : α → β)
    (x y : α) (isolated : R (row x) → R (row y) → row x = row y)
    (first : p x < p y)
    (second : (if R (row y) then q y else p y) <
              (if R (row x) then q x else p x))
    (base hybrid : Mask α) (a : base x) (b : ¬ base y)
    (c : ¬ hybrid x) (d : hybrid y) :
    (row x = row y ∧ R (row x) ∧ p x < p y ∧ q y < q x) ∨
    (¬ R (row x) ∧ base x ≠ hybrid x) ∨
    (¬ R (row y) ∧ base y ≠ hybrid y) := by
  by_cases i : R (row x)
  · by_cases j : R (row y)
    · exact .inl ⟨isolated i j,i,first,by simpa [i,j] using second⟩
    · exact .inr (.inr ⟨j,by grind⟩)
  · exact .inr (.inl ⟨i,by grind⟩)

/-- Selected X labels missing at baseline or surviving the switch
cost an error each. So does each rejected mate. -/
theorem localLoss (size lost stayed good wrong budget : Nat)
    (partners : size ≤ lost + stayed + good + wrong)
    (charge : lost + stayed + wrong ≤ budget) :
    size - good ≤ budget := by omega

/-- One ticket for each unmatched X label, with a list of competing
rows in its column. All isolated tickets fit in the scan budget. -/
theorem isolation (cs : List β) (tickets rivals : List α) (row : α → β)
    (clear : α → Mask β → Nat)
    (own : ∀ x ∈ tickets, row x ∈ cs)
    (other : ∀ x ∈ rivals, row x ∈ cs)
    (fair : ∀ x ∈ tickets, ∀ R S : Mask β,
      (∀ y, y ≠ row x → R y = S y) → clear x R = clear x S)
    (b w : Nat) (pos : 0 < b)
    (few : rivals.length ≤ b * tickets.length)
    (cover : ∀ R, tickets.length ≤ score tickets clear R +
      score rivals (red row (fun _ _ => 1)) R)
    (budget : ∀ R, score tickets (red row clear) R ≤ w) :
    tickets.length ≤ 4*b*w := by
  have h := WindowSample.bound (2*b-1) cs tickets rivals row clear
    own other fair _ _ cover budget
  rw [show 2*b-1+1 = 2*b by omega] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [show b * (4*b*w) = 2*b*(2*b*w) by
    simp only [Nat.mul_comm,Nat.mul_left_comm,show 4=2*2 from rfl]]
  rw [Nat.mul_assoc 2 b tickets.length] at h
  omega
end
end LinearMatroid.HybridCells
