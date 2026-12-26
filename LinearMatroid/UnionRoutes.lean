import LinearMatroid.ProjectedVariation
import LinearMatroid.LocalTransport

/-! Uniform substitution and paths through a matroid union. -/
namespace LinearMatroid.UnionRoutes
open SplitWidth ProjectedVariation
variable {α : Type}

/-- The gap to a uniform rank is the minimum of an increasing
nullity and a decreasing remaining rank. Both directed variations
are bounded by the largest gap, even on chains with arbitrary jumps. -/
theorem peak (a b : Mask α → Int) (k : Nat)
    (pos : ∀ X, 0 ≤ a X ∧ 0 ≤ b X)
    (up : ∀ X Y, le X Y → a X ≤ a Y)
    (down : ∀ X Y, le X Y → b Y ≤ b X)
    (gap : ∀ X, min (a X) (b X) ≤ k) :
    Cap (fun X => min (a X) (b X)) k ∧ Cap (fun X => -min (a X) (b X)) k := by
  have budget : Budget (fun X => min (a X) (b X)) (fun X => min (a X) k) k := by
    constructor
    · intro X; have := pos X; omega
    · intro X Y h; have := up X Y h; omega
    · intro X Y h
      have := up X Y h
      have := down X Y h
      have := gap X
      have := gap Y
      omega
  refine ⟨sound budget, sound (p := fun X => min (a X) k - min (a X) (b X)) ?_⟩
  constructor
  · intro X; have := gap X; have := pos X; omega
  · exact budget.rest
  · intro X Y h
    have e : min (a X) (k : Int) ≤ min (a Y) k := budget.up X Y h
    omega

/-- A minimiser contains all prefix losers and every colour is tight. -/
theorem saturation (rank outside localHits localRank outsideHits : Nat)
    (opt : rank = outside + localRank)
    (prefixHits : rank = outsideHits + localHits)
    (cover : outsideHits ≤ outside) (indep : localHits ≤ localRank) :
    outsideHits = outside ∧ localHits = localRank := by omega

inductive Path (E : α → α → Prop) (x : α) : α → Prop
  | refl : Path E x x
  | tail {y z} : Path E x y → E y z → Path E x z

/-- Any number of local transitions, even with repeated colours. -/
theorem propagate {E : α → α → Prop} {S : Mask α}
    (back : ∀ a b, E a b → S b → S a) {x y : α}
    (walk : Path E x y) : S y → S x := by
  induction walk with
  | refl => exact id
  | tail _ h ih => exact fun sy => ih (back _ _ h sy)

/-- Delayed winner times but exact loser times suffice for inversion. -/
theorem invert {p q P Q : α → Nat} {x y : α}
    (walk : LocalTransport.Route p q x y)
    (px : P x ≤ p x) (py : p y = P y) (qy : Q y ≤ q y) (qx : q x = Q x)
    (ne : P x ≠ P y) (other : Q y ≠ Q x) : P x < P y ∧ Q y < Q x := by
  have h : LocalTransport.Flow p q x y := by
    clear px py qy qx ne other
    induction walk with
    | start => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | step _ f ih => exact ⟨Nat.le_trans ih.1 f.1, Nat.le_trans f.2 ih.2⟩
  unfold LocalTransport.Flow at h
  omega

end LinearMatroid.UnionRoutes
