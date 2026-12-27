import LinearMatroid.SwingCut

/-! Jump over an arbitrarily tall segment of a reference order
when the remaining part of the true prefix has bounded height. -/
namespace LinearMatroid.Swing
open Classical SwapComponents IdealGap
variable {α : Type} (M : Rank α) (p : α → α → Prop)
  (xs : List α) (B S : Mask α)

theorem bridge (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (s : ideal p S)
    {I J : Mask α} (i : ideal p I) (j : ideal p J) (ij : Sub I J)
    (tight : hits xs B I = M.r I)
    (mid : hits xs B (fun x => joinMask S I x ∧ J x) = M.r (fun x => joinMask S I x ∧ J x))
    (level : α → Nat) (h k : Nat)
    (top : ∀ x, S x → ¬ J x → level x < h)
    (rise : ∀ x y, S y → ¬ J y → ¬ J x → p x y → level x < level y)
    (cap : LayerBudget M p (fun x => S x ∧ ¬ J x) k)
    {d : Nat}
    (prev : M.r I + M.r S ≤ M.r (joinMask S I) + hits xs B (fun x => I x ∧ S x) + d) :
    M.r J + M.r S ≤ M.r (joinMask S J) + hits xs B (fun x => J x ∧ S x) + (d+h*k) := by
  have si : ideal p (joinMask S I) := fun a b ab => Or.imp (s a b ab) (i a b ab)
  have diff : (fun x => joinMask S I x ∧ ¬ J x) = (fun x => S x ∧ ¬ J x) := by
    funext x; have := ij x; simp only [joinMask]; grind
  have toS (x) (u : joinMask S I x) (v : ¬ J x) : S x :=
    u.resolve_right (fun ix => v (ij x ix))
  have e := defectByHeight M p xs nd full _ _ si j level h k
    (fun x u v => top x (toS x u v) v)
    (fun x y u v => rise x y (toS y u v) v) (by rw [diff]; exact cap)
  have un : joinMask (joinMask S I) J = joinMask S J := by
    funext x; have := ij x; simp only [joinMask]; grind
  rw [un] at e
  have c (ys : List α) : hits ys B (fun x => joinMask S I x ∧ J x) +
      hits ys B (fun x => I x ∧ S x) = hits ys B I + hits ys B (fun x => J x ∧ S x) := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have := ij x
      simp only [hits,sizeOfMask,tally,joinMask] at *
      grind
  have := c xs
  omega
end LinearMatroid.Swing
