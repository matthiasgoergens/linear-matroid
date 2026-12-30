import LinearMatroid.FaceWidth
import LinearMatroid.PowerSurplus

/-! A closed vote is also a certificate for a contraction and deletion. -/
namespace LinearMatroid.FaceSurplus
open FaceVotes HalfVotes LocalOrder
variable {α : Type}

/-- Every outsider loses after contracting B minus Q. The list t
contains the cheaper labels. Even the cheaper labels in Q suffice. -/
theorem loses (M : Rank α) (T : Mask (Mask α)) (w : α → Nat)
    (Q B : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (arcs : ∀ y b, support y b → ∀ U, T U → U y → U b)
    (closed : Closed T w Q) (y : α) (out : ¬ Q y)
    (t : List α) (order : ∀ b, b ∉ t → w y < w b ∨ b = y) :
    let U := pool (fun b => B b ∧ ¬ Q b) Q t
    M.r (add y U) ≤ M.r U := by
  intro U
  apply Nat.le_of_not_gt
  intro inc
  apply Nat.not_lt_of_ge (span y)
  refine Rank.smaller ?_ inc
  intro b hb
  by_cases q : Q b
  · refine Or.inr ⟨Classical.byContradiction fun no => ?_, q⟩
    rcases order b no with lt | eq
    · exact out (closed b y q ⟨lt, arcs y b hb⟩)
    · exact out (eq ▸ q)
  exact Or.inl ⟨ins y b hb, q⟩

/-- q and l are the two opposite roundings of an antichain of size a.
The deficit need only be controlled on the second rounding. -/
theorem profit (n r ρ θ c q l kQ kL i a deficit : Rat)
    (density : r = ρ*n) (seed : c = r-kQ)
    (sizes : q+a = l+2*i) (ranks : kQ = kL+i)
    (bound : ρ*l-kL ≤ deficit) (votes : i ≤ a)
    (half : 1 ≤ 2*ρ) (price : θ ≤ ρ) (hq : 0 ≤ q) :
    (1-ρ)*a-deficit-(ρ-θ)*n ≤ θ*(n-q)-c := by
  have := Rat.mul_nonneg (show 0 ≤ 2*ρ-1 by grind) (show 0 ≤ a-i by grind)
  have := Rat.mul_nonneg (show 0 ≤ ρ-θ by grind) hq
  have h : θ*(n-q)-c = (1-ρ)*a-(ρ*l-kL)-(ρ-θ)*n + (2*ρ-1)*(a-i) + (ρ-θ)*q := by
    rw [seed, density, ranks, show q = l+2*i-a by grind]; grind
  rw [h]
  grind

/-- On the sample, u is the fractional mass and f the sum of positive
coordinate deficits. Off the sample the total deficit is at most z. -/
theorem sample (ρ s d u f z a deficit : Rat)
    (hr : 0 ≤ ρ) (hi : ρ ≤ 1) (hz : 0 ≤ z)
    (mass : ρ*s-z ≤ u) (inside : f ≤ ρ*(s-u))
    (outside : deficit ≤ f+z) (width : s-d ≤ a) :
    (1-ρ)*((1-ρ)*s-d)-2*z ≤ (1-ρ)*a-deficit := by
  have := Rat.mul_le_mul_of_nonneg_left mass hr
  have := Rat.mul_le_mul_of_nonneg_left width (show 0 ≤ 1-ρ by grind)
  have := Rat.mul_nonneg (show 0 ≤ 1-ρ by grind) hz
  grind

end LinearMatroid.FaceSurplus
