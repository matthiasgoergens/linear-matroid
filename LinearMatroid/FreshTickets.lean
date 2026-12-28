import LinearMatroid.ThinnedSquare
import LinearMatroid.SampleFibre

/-! Fresh ticket pools chosen after a mixed solve. Expectations are
scaled to common integer units. -/
namespace LinearMatroid.FreshTickets
open LocalOrder HiddenFrame SampleFibre
variable {α : Type}

/-- Only one shore of optional vertices needs to be compatible at a time. -/
theorem oneShore (M : Rank α) (A J T : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (col : ∀ y, A y → J y ∨ T y → ¬ Sp M (without A y) y)
    (adm : ∀ x, ¬ A x → J x ∨ T x → Sp M A x)
    (shore : ∀ x y, T x → T y → ¬ A x → A y → False)
    (safe : ∀ x t, (∃ a, xs = a ++ x::t) → ¬ A x → J x ∨ T x →
      ∀ y, A y → J y ∨ T y → y ∉ t → J x ∨ J y → Sp M (without A y) x) :
    let S : Mask α := fun x => J x ∨ T x
    let C : Mask α := fun x => A x ∧ ¬ S x
    ∀ x t, (∃ a, xs = a ++ x::t) → (pick M C S x t ↔ A x ∧ S x) := by
  intro S C
  apply (fibre M A S xs full nd).mpr
  refine ⟨fun y h => col y h.1 h.2,?_⟩
  intro x t pos sx ax
  refine ⟨adm x ax sx,?_⟩
  intro y hy nt
  apply safe x t pos ax sx y hy.1 hy.2 nt
  have := shore x y
  unfold S at *
  grind

theorem ownCoin (M : Rank α) (R : Mask α) (x : α) (t : List α) (fresh : x ∉ t) :
    Sp M (seen (add x R) t) x ↔ Sp M (seen R t) x := by
  rw [show seen (add x R) t = seen R t by funext y; unfold seen add; grind]

/-- q labels offered tickets, b expected activated neighbours. -/
theorem round (n s j f q b t z h v cost m : Nat)
    (tickets : 9*t = q) (paid : cost ≤ s+j+f+b+t)
    (filter : v+q+9*j ≤ n+9*z) (diag : z ≤ h) (residual : m+h ≤ v) :
    9*cost+4*m+27*j+3*q ≤ 4*n+32*h+9*s+9*f+9*b := by omega

/-- The pool of unblocked vertices recovers the old score in expectation. -/
theorem benchmark (n s j f q b d g : Nat)
    (pool : q+d = n) (price : b+g+j+f = d) (pilot : d = 3*j) (rate : 3*s = n) :
    27*j+3*q = 9*s+9*f+9*b+9*g := by omega

/-- When each retained incidence trial contributes one target copy,
a smaller cover gives a larger empirical score. -/
theorem cover (k u q q' c c' r r' e : Nat)
    (left : r+q = u) (right : r'+q' = u)
    (bill : k*r + 3*c ≤ k*r' + 3*c' + e) :
    3*(k*q') + 9*c ≤ 3*(k*q) + 9*c' + 3*e := by
  have := congrArg (fun z => k*z) (left.trans right.symm)
  simp only [Nat.mul_add] at this
  omega

theorem combine (n s j f q b k h m cost tail gap : Nat)
    (first : 9*cost+4*m+27*j+3*q ≤ 4*n+32*h+9*s+9*f+9*b)
    (next : 9*tail+32*h ≤ 4*m+32*k)
    (budget : 32*k+9*s+9*f+9*b+gap ≤ 5*n+27*j+3*q) :
    9*(cost+tail)+gap ≤ 9*n := by omega

end LinearMatroid.FreshTickets
