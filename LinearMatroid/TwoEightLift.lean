import LinearMatroid.TwoEightBlock
import LinearMatroid.TwoSampleLift

/-! The eight-wide transfer shares the witness and monotonicity proofs
of the four-wide transfer. Only the threshold scale changes. -/
namespace LinearMatroid.Two.Eight
open Offline

export Sample (View View.live View.rej view Protect more mono Same absent join_left join_right)

/-- The one step at which a representative is rejected is paid for
by the floor. Protection against all preceding maximum removals is
paid for by the ceiling of the live size. -/
theorem propagate {u v : View} (k n : Nat) (h : Protect u v)
    (mon : u.lo.live ≤ u.hi.live) (cnt : u.lo.rejected ≤ u.hi.rejected) (small : u.lo.live ≤ 8*v.lo.live) :
    Protect (more u k n) (more v (k/8) ((n+7)/8)) := by
  have stay (r : u.rej) : (more u k n).rej := by
    simp only [View.rej,more] at r ⊢
    omega
  constructor
  · intro d
    by_cases r : v.rej
    · exact stay (h.rejected r)
    have j : v.live ∧ v.lo.live < k/8 := by
      simp only [View.rej,View.live,more] at r d ⊢
      omega
    rcases h.undecided j.1 with f|f
    · exact stay f
    have := j.2
    simp only [View.live,View.rej,more] at f ⊢
    -- When the two thresholds agree on the previous rejected count,
    -- their difference now comes from the newly rejected live keys.
    omega
  · intro d
    have j : v.live ∧ v.lo.live - k/8 < (n+7)/8 := by
      simp only [View.live,more] at d ⊢
      omega
    rcases h.undecided j.1 with f|f
    · exact .inl (stay f)
    have := j.2
    simp only [View.live,View.rej,more] at f ⊢
    omega

def span (s t : Tree) (w : Weight) := ∀ i, (eval (cheap w i) s).live ≤ 8*(eval (cheap w i) t).live

theorem pop {s t : Tree} {w : Weight} {x y : Nat} {k j m : Nat}
    (h : Protect (view s w x) (view t w y)) (le : w x ≤ w y)
    (g : span s t w)
    (cap : size t - k/8 - m = (size s - k - j + 7)/8) :
    Protect (view (.batch s [] k j) w x) (view (.batch t [] (k/8) m) w y) := by
  have bound := Nat.le_trans (mono s w _ _ le).1 (g _)
  have inc := mono s w (w x) (w x+1) (by omega)
  apply (propagate k (size s-k-j) h inc.1 inc.2 bound).of_same
  · simp [Same,View.live,View.rej,more,view,eval,act,size_eq]
  · simp [Same,View.live,View.rej,more,view,eval,act,size_eq,cap]

end LinearMatroid.Two.Eight
