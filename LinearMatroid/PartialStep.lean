import LinearMatroid.LocalOrder

/-! One-sided progress from the sparse side of a density cut.
The partition theorem and construction of parallel extensions are external.
The two ranks are r-a and h-a where h is the size of the dense set. -/
namespace LinearMatroid.PartialStep
open LocalOrder
variable {α : Type}

/-- Optimality of the density cut against an enlargement by x labels. -/
theorem outside (a b x : Nat) (optimal : x + 2*a ≤ 2*b) :
    x ≤ 2*(b-a) := by omega

/-- Against a reduction by x labels, in dual restriction rank. -/
theorem inside (a b x : Nat) (optimal : 2*a ≤ x + 2*b) :
    x ≤ 2*(x+b-a) := by omega

/-- Compare the density maximiser with the empty set and the whole set. -/
theorem large (n r h a : Nat) (empty : 2*a ≤ h) (full : n+2*a ≤ h+2*r) :
    n ≤ 4*max (r-a) (h-a) := by omega

/-- Earlier original labels outside the contracted side and the entire
contracted side suffice. Later padding never enters the cheaper tail. -/
theorem lift (M : Rank α) (C : Mask α) (x : α) (t : List α)
    (win : pick M C (fun y => ¬ C y) x t) :
    takeItem M allItems x t := by
  refine ⟨trivial, Rank.smaller ?_ win.2⟩
  intro y hy
  by_cases h : C y
  · exact .inl h
  exact .inr ⟨hy.1,h⟩

/-- Dually, a loss in a restriction is final. -/
theorem reject (M : Rank α) (A : Mask α) (x : α) (t : List α)
    (hx : A x) (loss : ¬ takeItem M A x t) :
    ¬ takeItem M allItems x t :=
  fun h => loss (restrict_take (fun _ _ => trivial) hx h)

/-- A call of padded size 2q returns w real winners, at least q/k.
The remaining instance has size m. Account for the smaller instance
and all work on it without assuming that the same side wins next time. -/
inductive Run (k : Nat) : Nat → Nat → Nat → Prop
  | done : Run k 0 0 0
  | step {m q w calls volume : Nat} (big : m+w ≤ 4*q)
      (fraction : q ≤ k*w) (rest : Run k m calls volume) :
      Run k (m+w) (m+w+calls) (2*q+volume)

theorem cost {k n calls volume : Nat} (h : Run k n calls volume) :
    calls ≤ 4*k*n ∧ volume ≤ 2*k*n := by
  induction h with
  | done => simp
  | step big fraction _ ih =>
    simp only [Nat.mul_add, Nat.mul_assoc]
    simp only [Nat.mul_assoc] at ih
    omega

/-- If a soft report covers all losers and has e extra labels, the
unreported winners leave residual rank e. -/
theorem excess (n r reports e winners : Nat) (hr : r ≤ n)
    (report : reports = n-r+e) (unreported : winners+reports = n) :
    r = winners+e := by omega

end LinearMatroid.PartialStep
