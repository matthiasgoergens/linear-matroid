import LinearMatroid.ImprovingPaths

/-! GEOMETRIC_PATHS.md. A row with a unique improving neighbour
can pay for contracting that neighbour. -/
namespace LinearMatroid.GeometricPaths
open HiddenFrame Freeze LocalOrder
variable {α : Type} {M : Rank α} {b y a c : α}

/-- The other rows span every label cheaper than the private row's
only improving outsider, but not the outsider. -/
theorem cheapest {H P : Mask α} (outside : ¬ Sp M H y)
    (earlier : ∀ x, P x → Sp M H x)
    (xs : List α) (full : ∀ x, x ∈ xs) : ¬ Sp M P y := by
  have widen (s : List α) (h : Sp M (fun x => H x ∨ (P x ∧ x ∈ s)) y) :
      Sp M H y := by
    induction s with
    | nil => simpa using h
    | cons x t ih =>
      apply ih
      by_cases p : P x
      · apply substSpan (b := x)
        · exact up h (by unfold Sub add; simp only [List.mem_cons]; grind)
        · exact up (earlier x p) (fun _ hx => .inl hx)
      · exact up h (by unfold Sub; simp only [List.mem_cons]; grind)
  intro h
  exact outside (widen xs (up h (fun x hx => .inr ⟨hx,full x⟩)))

/-- After contracting y, its dearest private neighbour b gets a
two-endpoint explanation. Other omitted rows may be predecessors. -/
theorem redirect {U C P Q D : Mask α}
    (span : Sp M (add b U) y) (essential : ¬ Sp M U y)
    (contract : C y)
    (inactive : ∀ x, U x → ¬ Q x → P x)
    (dearest : ∀ x, U x → Q x → D x → P x)
    (two : ∀ x, U x → Q x → ¬ D x → x = a ∨ x = c) :
    Sp M (add a (add c (join C P))) b := by
  apply up (exch span essential)
  intro x hx
  rcases hx with rfl | h
  · exact .inr (.inr (.inl contract))
  by_cases q : Q x
  · by_cases d : D x
    · exact .inr (.inr (.inr (dearest x h q d)))
    exact (two x h q d).elim Or.inl (fun e => .inr (.inl e))
  exact .inr (.inr (.inr (inactive x h q)))

/-- Degree d, with all costs in units of 1/(147 * 5^d). -/
def mixed (d : Nat) :=
  (if 3 ≤ d then 22 * 5^d else 0) +
  (if 2 ≤ d then 125 * (5^d - 3^d) else 0)

theorem discount (d : Nat) :
    mixed d ≤ min (40*d*5^d) (147*5^d - 125*3^d) := by
  have p : 3^d ≤ 5^d := Nat.pow_le_pow_left (by decide) _
  match d with
  | 0 | 1 | 2 | 3 => decide
  | t+4 =>
    have h := Nat.mul_le_mul_right (5^(t+4)) (show 147 ≤ 40*(t+4) by omega)
    simp only [mixed, ite_eq_left (show 3 ≤ t+4 by omega), ite_eq_left (show 2 ≤ t+4 by omega)]
    omega

/-- The sharper fractional capacity also pays for eleven covers
with at most three uses of each arc. -/
theorem eleven (d : Nat) :
    11 * mixed d ≤ 147 * min 11 (3*d) * 5^d := by
  have h := discount d
  have u : mixed d ≤ 147 * 5^d := by omega
  by_cases l : 11 ≤ 3*d
  · rw [Nat.min_eq_left l]; omega
  · rw [Nat.min_eq_right (by omega), Nat.mul_assoc 147, Nat.mul_assoc 3]
    rw [Nat.mul_assoc 40 d] at h
    omega

end LinearMatroid.GeometricPaths
