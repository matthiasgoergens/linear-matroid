import LinearMatroid.ImprovingCuts

/-! Learning two-endpoint supports modulo an unknown quotient. -/
namespace LinearMatroid.HiddenFrame
open Freeze LocalOrder
variable {α : Type}

def Sp (M : Rank α) (X : Mask α) (x : α) := M.r (add x X) ≤ M.r X

theorem up {M : Rank α} {X Y : Mask α} {x : α}
    (s : Sp M X x) (xy : Sub X Y) : Sp M Y x :=
  Nat.le_of_not_gt fun h => Nat.not_lt_of_ge s (Rank.smaller xy h)

theorem exch {M : Rank α} {X : Mask α} {x b : α}
    (s : Sp M (add b X) x) (fresh : ¬ Sp M X x) : Sp M (add x X) b := by
  have := M.step b X
  unfold Sp at *
  rw [show add b (add x X) = add x (add b X) by
    funext z; simp [add, or_left_comm]]
  omega

theorem substSpan {M : Rank α} {X : Mask α} {x b : α}
    (s : Sp M (add b X) x) (dep : Sp M X b) : Sp M X x := by
  have e : add b (add x X) = add x (add b X) := by
    funext z; simp [add, or_left_comm]
  have h := M.step b (add x X)
  rw [e] at h
  unfold Sp at *
  omega

/-- An essential endpoint absent from the hidden explanation
is spanned by the remaining rows in the quotient. -/
theorem exception (M N : Rank α) (X T : Mask α) (x b : α)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (uses : Sp M (add b X) x) (essential : ¬ Sp M X x)
    (hidden : Sp N T x) : Sp N (join X T) b :=
  substSpan (b := x)
    (up (quot _ _ (exch uses essential)) (by unfold Sub add join; grind))
    (up hidden (fun _ h => Or.inr h))

theorem monotone (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    {X Y : Mask α} (sub : Sub X Y) : M.r X + N.r Y ≤ M.r Y + N.r X := by
  have cmp (l : List α) : tally (pick N X Y) l ≤ tally (pick M X Y) l := by
    induction l with
    | nil => simp [tally]
    | cons x t ih =>
      have step (h : pick N X Y x t) : pick M X Y x t :=
        ⟨h.1,Nat.lt_of_not_ge fun e => Nat.not_lt_of_ge (quot _ _ e) h.2⟩
      simp only [tally]; grind
  have a := total M X Y xs
  have b := total N X Y xs
  have eq : pool X Y xs = Y := by
    funext z; simp [pool, seen, full]; exact sub z
  rw [eq] at a b
  have := cmp xs
  omega

theorem charge (M N : Rank α) (X : Mask α) (x : α)
    (fail : ¬ Sp M X x) (hidden : Sp N X x) :
    M.r X + N.r (add x X) + 1 ≤ M.r (add x X) + N.r X := by
  unfold Sp at *
  omega

/-- An earlier incident label in the hyperplane can forget its slot. -/
theorem forget (M : Rank α) (H U : Mask α) (x b : α)
    (sub : Sub U H) (outside : ¬ Sp M H b) (inside : Sp M H x)
    (uses : Sp M (add b U) x) : Sp M U x := by
  apply Classical.byContradiction
  intro fresh
  exact outside (substSpan (b := x)
    (up (exch uses fresh) (by unfold Sub add at *; grind)) inside)

/-- Pivot x is contracted. A later label y may use its cheaper
privileged predecessors and the other endpoint of x, all in D. -/
theorem redirect (M : Rank α) (D U V : Mask α) (x y b : α)
    (pivot : Sp M (add b U) x) (essential : ¬ Sp M U x)
    (old : Sp M (add b V) y) (hu : Sub U D) (hv : Sub V D) :
    Sp M (add x D) y :=
  substSpan (b := b) (up old (by unfold Sub add at *; grind))
    (up (exch pivot essential) (by unfold Sub add at *; grind))

theorem smallRank (n r h keep sample filtered : Nat)
    (small : 16*r ≤ n) (holes : 16*h ≤ n) (size : keep ≤ 2*r+h)
    (pilot : 2*sample ≤ n+keep) (filter : filtered ≤ 2*r+keep) :
    32*(sample+filtered) ≤ 29*n := by omega

end LinearMatroid.HiddenFrame
