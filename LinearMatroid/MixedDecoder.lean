import LinearMatroid.DirectExchange
import LinearMatroid.SwapQueries

/-! Exact criterion for a fixed mixture of membership and comparison bits. -/
namespace LinearMatroid.MixedDecoder
open SwapComponents
variable {α : Type} {M : Rank α} {R : α → α → Prop} {W : Mask α} {F : α → α → Prop}

def determines (M : Rank α) (R : α → α → Prop) (W : Mask α) (F : α → α → Prop) :=
  ∀ u v : α → Nat, valid R u → valid R v →
    (∀ z, W z → (win M u z ↔ win M v z)) →
    (∀ a b, F a b → (u a < u b ↔ v a < v b)) →
    ∀ z, win M u z ↔ win M v z

def hits (M : Rank α) (R : α → α → Prop) (W : Mask α) (F : α → α → Prop) :=
  ∀ x y, edge M R x y → W x ∨ W y ∨ F x y ∨ F y x

theorem required {w : α → Nat} {n : Nat} (hw : valid R w) (bound : ∀ a, w a < n)
    (dec : determines M R W F) : hits M R W F := by
  intro x y e
  apply Classical.byContradiction
  intro no
  obtain ⟨u,v,hu,hv,yes,lose,cmp⟩ := necessary hw bound e
  apply lose
  refine (dec u v hu hv ?_ ?_ x).mp yes
  · intro z hz
    have eq : (fun a => u a < u z) = (fun a => v a < v z) := by
      funext a
      exact propext (cmp a z (by grind))
    unfold win
    dsimp only
    rw [eq]
  · exact fun a b h => cmp a b (by grind)

theorem sufficient (xs : List α) (full : ∀ z, z ∈ xs) (hit : hits M R W F) :
    determines M R W F := by
  have pack (f : α → Nat) (h : valid R f) :
      ∃ p : InversionMatch.Order α, p.pos = f := by
    refine ⟨⟨f,fun {a b} => h.1 a b,(xs.map f).sum+1,fun a => ?_⟩,rfl⟩
    have bound (ys : List α) (mem : a ∈ ys) : f a ≤ (ys.map f).sum := by
      induction ys with
      | nil => simp at mem
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp mem with d|m
        · subst z; omega
        · have := ih m
          omega
    exact Nat.lt_succ_of_le (bound xs (full a))
  have one (u v : α → Nat) (hu : valid R u) (hv : valid R v)
      (same : ∀ z, W z → (win M u z ↔ win M v z))
      (cmp : ∀ a b, F a b → (u a < u b ↔ v a < v b))
      (x : α) (a : win M u x) : win M v x := by
    apply Classical.byContradiction
    intro b
    obtain ⟨p,rfl⟩ := pack u hu
    obtain ⟨q,rfl⟩ := pack v hv
    obtain ⟨y,yes,no,e,xy,yx⟩ := DirectExchange.opposite
      (p := p) (q := q) (R := R) (M := M) (x := x) hu.2 hv.2 a b
    rcases hit x y e with hx|hy|f|f
    · exact b ((same x hx).mp a)
    · exact no ((same y hy).mpr yes)
    · exact Nat.lt_asymm ((cmp x y f).mp xy) yx
    · exact Nat.lt_asymm xy ((cmp y x f).mpr yx)
  intro u v hu hv s c x
  exact ⟨one u v hu hv s c x,one v u hv hu (fun z h => (s z h).symm)
    (fun a b h => (c a b h).symm) x⟩

theorem criterion (xs : List α) (full : ∀ z, z ∈ xs)
    {w : α → Nat} {n : Nat} (hw : valid R w) (bound : ∀ a, w a < n) :
    determines M R W F ↔ hits M R W F :=
  ⟨required hw bound,sufficient xs full⟩

end LinearMatroid.MixedDecoder
