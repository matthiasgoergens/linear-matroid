import LinearMatroid.SpanGrid

/-! Compute a prefix flat without locating the keys which enter it
late. The current minor is supplied as a rank function. -/
namespace LinearMatroid.FlatSplit
open LocalTimes TreeSpans
variable {α : Type} {M : Rank α} {w lo hi : α → Nat} {z : Nat}

def inside (hi : α → Nat) (z : Nat) : Mask α := fun x => hi x ≤ z
def pending (M : Rank α) (lo hi : α → Nat) (z : Nat) (x : α) :=
  lo x < z ∧ ¬spans M (inside hi z) x

variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem finish (low : ∀ y, lo y < w y) (high : ∀ y, w y ≤ hi y)
    (done : ∀ y, ¬ pending M lo hi z y) (x : α) :
    spans M (inside hi z) x ↔ spans M (fun y => w y ≤ z) x := by
  constructor
  · exact fun h g => h (Rank.smaller (fun y p => Nat.le_trans (high y) p) g)
  intro h
  apply through xs full h
  exact fun y hy => Classical.byContradiction fun g =>
    done y ⟨Nat.lt_of_lt_of_le (low y) hy,g⟩

theorem live {x : α} {t : Nat} (low : ∀ y, lo y < w y)
    (p : pending M lo hi z x)
    (first : ∀ y, pending M lo hi z y → lo x ≤ lo y)
    (covered : spans M (fun y => w y ≤ t) x) :
    lo x < t ∧ z < hi x := by
  constructor
  · apply Nat.lt_of_not_ge
    intro e
    apply p.2
    apply through xs full covered
    intro y hy
    apply Classical.byContradiction
    intro g
    have := low y
    have := p.1
    have := first y ⟨by omega,g⟩
    omega
  · apply Nat.lt_of_not_ge
    intro e
    exact p.2 (flat xs full (fun _ h => h) e rfl)

omit full

/-- If a hit in [l,u] is followed by another live test, the next
cut lies inside [l,u), and the true terminal must be strictly inside
the probe interval. Terminal [s,f] either lies wholly on one side
of the next cut or the stopping rule would have been violated. -/
theorem hit {l u z s f t w lo hi : Nat}
    (cacheL : l ≤ lo+1) (cacheR : hi ≤ u)
    (liveL : lo < t) (liveR : z < hi) (ask : lo < z)
    (truth : s ≤ t ∧ t ≤ f) (early : t ≤ w) (cap : w ≤ hi)
    (nested : f < l ∨ u < s ∨ (s ≤ l ∧ u ≤ f) ∨ (l ≤ s ∧ f ≤ u))
    (cut : f ≤ z ∨ z < s) :
    l ≤ s ∧ f ≤ u ∧ (l < s ∨ f < u) := by omega

theorem right {t f u lo : Nat} (truth : t ≤ f) (discount : f ≤ u)
    (cache : u ≤ lo) : ¬ lo < t := by omega

theorem shrink {w subtree cont : Nat} (large : w < 4*subtree)
    (small : 2*cont ≤ w) :
    8*(w-subtree) ≤ 7*w ∧ 4*(w+cont) ≤ 7*w ∧
    4*(2*w-subtree) ≤ 7*w := by omega

/-- A forest loses one edge per new component. A child can
spend at most rank minus one, since it starts connected. -/
theorem branches {start finish rank childEdges : Nat}
    (split : start ≤ finish) (budget : childEdges + finish ≤ rank) :
    (finish - start) + childEdges + start ≤ rank := by omega

end LinearMatroid.FlatSplit
