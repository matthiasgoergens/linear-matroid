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

namespace LinearMatroid.UnionRoutes
open SplitWidth ProjectedVariation
variable {α β : Type}

/-- A local substitution on a hidden mask. Size counts the active
members of this operand's support. -/
structure Edit (β : Type) where
  size : Mask β → Int
  rank : Mask β → Int
  quota : Int
  error : Nat
  above : ∀ X, rank X ≤ min (size X) quota
  mono : ∀ X Y, le X Y → rank X ≤ rank Y
  growth : ∀ X Y, le X Y → rank Y - rank X ≤ size Y - size X
  near : ∀ X, min (size X) quota - rank X ≤ error

def gap (e : Edit β) (Y : Mask β) := min (e.size Y) e.quota - e.rank Y

theorem both (e : Edit β) :
    Cap (gap e) e.error ∧ Cap (fun X => -gap e X) e.error := by
  have eq : gap e = fun X => min (e.size X - e.rank X) (e.quota - e.rank X) := by
    funext X
    unfold gap
    omega
  rw [eq]
  apply peak
  · intro X; have := e.above X; omega
  · intro X Y h; have := e.growth X Y h; omega
  · intro X Y h; have := e.mono X Y h; omega
  · intro X; have := e.near X; omega

def amount (es : List (Edit β)) (Y : Mask β) := (es.map fun e => gap e Y).sum
def bill (es : List (Edit β)) := (es.map Edit.error).sum

theorem combine {f g : Mask β → Int} {k m : Nat} (a : Cap f k) (b : Cap g m) :
    Cap (fun X => f X + g X) (k+m) := by
  obtain ⟨p,h⟩ := complete a
  obtain ⟨q,j⟩ := complete b
  apply sound (p := fun X => p X + q X)
  constructor
  · intro X; have := h.bounds X; have := j.bounds X; omega
  · intro X Y l; have := h.up X Y l; have := j.up X Y l; omega
  · intro X Y l; have := h.rest X Y l; have := j.rest X Y l; omega

theorem allEdits (es : List (Edit β)) :
    Cap (amount es) (bill es) ∧ Cap (fun X => -amount es X) (bill es) := by
  induction es with
  | nil =>
    have z : Cap (fun _ : Mask β => 0) 0 := by
      apply sound (p := fun _ => 0)
      constructor <;> simp
    exact ⟨z,by simpa [amount,bill] using z⟩
  | cons e es ih =>
    constructor
    · exact combine (both e).1 ih.1
    · simpa only [amount,bill,List.map_cons,List.sum_cons,Int.neg_add] using
        combine (both e).2 ih.2

/-- Uniformising arbitrarily many overlapping terms in a joint
submodular minimum, with no assumption on intermediate minima. -/
theorem projected (es : List (Edit β)) (finiteMin : ∀ c : Mask β → Int, ∃ m, Opt c m)
    (f g : Mask α → Mask β → Int) (F G : Mask α → Int)
    (edits : ∀ X Y, g X Y - f X Y = amount es Y)
    (sf : Joint f) (sg : Joint g)
    (lo : ∀ X, Opt (f X) (F X)) (hi : ∀ X, Opt (g X) (G X)) :
    Cap (fun X => G X - F X) (bill es) ∧ Cap (fun X => F X - G X) (bill es) := by
  have h := allEdits es
  exact ⟨contract _ _ h.1 (fun _ y => y) (fun _ _ _ _ _ l => l)
      finiteMin f g F G edits sf sg lo hi,
    contract _ _ h.2 (fun _ y => y) (fun _ _ _ _ _ l => l)
      finiteMin g f G F (by intro X Y; have := edits X Y; omega) sg sf hi lo⟩

end LinearMatroid.UnionRoutes
