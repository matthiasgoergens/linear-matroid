import LinearMatroid.ParkedExtrema

/-! Two candidates buy a forecast attempt. A query that has exhausted
its prices must spend a distinct early incidence on the discarded key. -/
namespace LinearMatroid.TotalExtrema
variable {α : Type}

theorem discard {w : α → Nat} (Q : α → Prop) (x y : α)
    (mem : Q x) (lt : w x < w y) (z : α) :
    (Q z ∧ ∀ t, Q t → w z ≤ w t) ↔
    ((Q z ∧ z ≠ y) ∧ ∀ t, Q t ∧ t ≠ y → w z ≤ w t) := by
  constructor
  · rintro ⟨hz,m⟩
    have b := m x mem
    exact ⟨⟨hz,fun e => by subst z; omega⟩,fun t h => m t h.1⟩
  · rintro ⟨⟨hz,_⟩,m⟩
    refine ⟨hz,fun t ht => ?_⟩
    by_cases h : t = y
    · have := m x ⟨mem,fun e => by rw [e] at lt; omega⟩
      subst t
      omega
    exact m t ⟨ht,h⟩

theorem paid {prices : Nat → Prop} {a h p u v : Nat}
    (incident : prices p) (checked : a < p)
    (first : u < h) (second : v < h)
    (invalid : ¬ ∃ t, prices t ∧ a < t ∧ t < h) :
    max u v < p := by
  have : h ≤ p := Nat.le_of_not_gt fun lt => invalid ⟨p,incident,checked,lt⟩
  omega

/-- All right misses after the first unboosted valid right miss
are invalid. All left penalties use the incidence budget separately. -/
theorem budget {D p E l r b W : Nat}
    (run : SpanForecast.Run (D+E) l r W)
    (mass : 4^b ≤ W) (rights : r ≤ b+p+E) :
    l+r+p ≤ 6*D+8*p+13*E+5 := by
  have := SpanForecast.budget (n := p+E) run mass (by omega)
  omega

theorem interval (lo w kth u x : Nat) (low : lo ≤ w)
    (bound : u ≤ max kth w) (early : x < u) :
    lo ≤ max kth w ∧ (x < kth ∨ x < w) := by omega

theorem dense (n k bad exc rows : Nat) (pos : 1 ≤ k)
    (cover : 8*exc ≤ n) (rank : n ≤ 2*rows)
    (total : 8*k*bad ≤ k*n) :
    n ≤ 4*(rows-exc-bad) := by
  rw [Nat.mul_comm 8, Nat.mul_assoc] at total
  have := Nat.le_of_mul_le_mul_left total pos
  omega

end LinearMatroid.TotalExtrema
