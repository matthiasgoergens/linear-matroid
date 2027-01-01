import LinearMatroid.Freeze

/-! The rank-one blocks exposed by a maximum directed cut. -/
namespace LinearMatroid.DuelCut
open Freeze
variable {α : Type}

/-- Removing any element of a smallest maximum loses one unit.
Hence adding those labels one at a time always earns a unit. -/
theorem fullGain (small next prev peak : Nat)
    (strict : prev < peak) (diminish : peak + small ≤ prev + next)
    (unit : next ≤ small + 1) : next = small + 1 := by omega

/-- If the V exchange succeeds, a second U direction would
augment the maximum common independent set at the adjacent cut.
P is L+B and Q is (R-i)+B. -/
theorem parallel (U V : Rank α) (P Q : Mask α) (i x : α)
    (support : V.r Q < V.r (add x Q))
    (maximal : U.r P + 2 ≤ U.r (add i (add x P)) →
      V.r Q < V.r (add x Q) → False) :
    U.r (add i (add x P)) ≤ U.r P + 1 := by
  apply Classical.byContradiction; intro h
  exact maximal (by omega) support

/-- No nonloop can move with two independent anchors. -/
theorem unique (M : Rank α) (p : Mask α) (x i j : α)
    (free : M.r p < M.r (add x p))
    (one : M.r (add i (add x p)) ≤ M.r p + 1)
    (two : M.r (add j (add x p)) ≤ M.r p + 1)
    (ind : M.r p + 2 ≤ M.r (add j (add i p))) : False := by
  have h := M.diminish j (add x p) (add i (add x p)) (fun _ t => Or.inr t)
  have s := (M.step x (add j (add i p))).1
  rw [show add x (add j (add i p)) = add j (add i (add x p)) by
    funext z; simp only [add]; grind] at s
  omega

theorem pairs (m K t n : Nat) (nonloops : m ≤ t+2*K)
    (span : t ≤ K+n) : m ≤ n+3*K := by omega

/-- At most one winner per class. Count the winners from the
favoured classes by bounding the contribution of all others. -/
theorem votes (classes K fav wins other : Nat)
    (rank : classes ≤ wins + other + K)
    (rest : other + fav ≤ classes) : fav ≤ wins + K := by omega

theorem duel (m K n f g u v : Nat)
    (many : m ≤ n+3*K) (partition : f+g=n)
    (forward : f ≤ u+K) (reverse : g ≤ v+K) :
    m ≤ u+v+5*K := by omega

end LinearMatroid.DuelCut
