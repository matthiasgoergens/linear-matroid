import LinearMatroid.OrderedRepair
import LinearMatroid.ProxyLoad

/-! One block proxy, two quotient filters and their shared cut. -/
namespace LinearMatroid.MatrixRepair
open LocalOrder ProxyLoad
variable {α : Type}

/-- The proxy optimum may replace the entire ground of the common
quotient. Its restricted winners are certified in the target. -/
theorem certify (M P Q : Rank α) (qm : lifts Q M) (qp : lifts Q P)
    (xs : List α) (full : ∀ y, y ∈ xs) (H : Mask α)
    (report : ∀ x t, (∃ a, xs = a ++ x::t) → (H x ↔ takeItem P allItems x t))
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t)
    (win : takeItem Q H x t) : takeItem M allItems x t := by
  have sub : ∀ y u, (∃ a, xs = a ++ y::u) →
      takeItem Q allItems y u → takeItem Q H y u := by
    intro y u h w
    have hy := (report y u h).mpr ⟨trivial,qp _ _ w.2⟩
    exact restrict_take (fun _ _ => trivial) hy w
  have bound : tally (takeItem Q H) xs ≤ tally (takeItem Q allItems) xs := by
    rw [greedy_rank, greedy_rank]
    have a := total Q (seen H xs) allItems xs
    rw [show pool (seen H xs) allItems xs = seen allItems xs by
      funext y; simp [pool,seen,full,allItems]] at a
    omega
  exact ⟨trivial,qm _ _ (((exact_at sub bound x t pos).mpr win).2)⟩

/-- Each block loses only the pivots removed when it changes shores. -/
theorem extra (h kept lost enlarged : Nat) (pivots : h ≤ kept+lost)
    (maximal : enlarged ≤ h) : enlarged-kept ≤ lost := by omega

theorem completion (h reverse k s t rank : Nat) (budget : h+reverse ≤ k)
    (first : s ≤ h+h) (second : t ≤ h+h)
    (sum : rank ≤ s+t+h+reverse) : rank ≤ 5*k := by omega

/-- Projecting a basis away from a k-space. ux and uy are dimensions
of its two coordinate images, x and y the numbers of basis vectors. -/
theorem projected (k ux uy x y : Nat) (a : ux ≤ x) (b : uy ≤ y)
    (c : ux ≤ k) (d : uy ≤ k) (e : k ≤ ux+uy) :
    (x-(k-uy)) + (y-(k-ux)) - (x+y-k) = ux+uy-k := by omega

/-- The two Sylvester inequalities pay for both sample cuts together. -/
theorem shared (k ux uy vx vy s t : Nat)
    (u : k ≤ ux+uy) (v : k ≤ vx+vy)
    (xy : ux+vy ≤ s+k) (yx : uy+vx ≤ t+k) :
    (ux+uy-k) + (vx+vy-k) ≤ s+t := by omega

/-- Join two partitions, using ordered slices of the first.
The two rank discrepancies cost at most twice its budget each. -/
theorem refineBound (p q x y dx dy r : Nat)
    (left : x ≤ dx+2*p) (right : y ≤ dy+2*p)
    (average : dx+dy-r ≤ 2*q) :
    x+y-r ≤ 4*p+2*q := by omega

/-- Summing the backwards refinement when consecutive allowances
fall by at least four. -/
theorem nested (p q u v : Nat) (ratio : 4*v ≤ u)
    (today : p ≤ u) (later : q ≤ 8*v) : 4*p+2*q ≤ 8*u := by omega

end LinearMatroid.MatrixRepair
