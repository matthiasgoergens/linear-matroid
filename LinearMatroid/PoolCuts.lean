import Std

/-! Intersecting two-sided release reports. Counts are per old key,
so the estimates still work with arbitrary overlaps between pools. -/
namespace LinearMatroid.PoolCuts

variable {I X : Type}

def pool (sides : List (I → Prop)) (old : (I → Prop) → X → Prop)
    (block : I → Prop) (x : X) : Prop :=
  ∀ S ∈ sides, (∀ i, block i → S i) → old S x

theorem safe (sides : List (I → Prop)) (old actual : (I → Prop) → X → Prop)
    (sub : ∀ A x, actual A x → old A x)
    (mono : ∀ A S, (∀ i, A i → S i) → ∀ x, old A x → old S x)
    (block : I → Prop) (x : X) (hit : actual block x) :
    pool sides old block x := by
  intro S _ h
  exact mono block S h x (sub _ _ hit)

/-- A binary refinement of a block. Each fork carries the two reports
for the global cut used to separate its two child blocks. -/
inductive Plan (X : Type) where
  | leaf (out : X → Bool)
  | fork (left right : X → Bool) (a b : Plan X)

def count (x : X) : Plan X → Nat
  | .leaf f => (f x).toNat
  | .fork _ _ a b => count x a + count x b

def charge (x : X) : Plan X → Nat
  | .leaf _ => 0
  | .fork l r a b => (l x && r x).toNat + charge x a + charge x b

def valid (x : X) : Plan X → Prop
  | .leaf _ => True
  | .fork l r a b =>
    (0 < count x a → l x = true) ∧ (0 < count x b → r x = true) ∧
    valid x a ∧ valid x b

/-- Every copy beyond the first has a distinct branching event. -/
theorem copies (x : X) (t : Plan X) (h : valid x t) :
    count x t ≤ 1 + charge x t := by
  induction t with
  | leaf f => cases e : f x <;> simp [count, charge, e]
  | fork l r a b ia ib =>
    rw [valid] at h
    specialize ia h.2.2.1
    specialize ib h.2.2.2
    rw [count, charge]
    by_cases ha : 0 < count x a
    · by_cases hb : 0 < count x b
      · rw [h.1 ha, h.2.1 hb]
        simp
        omega
      · omega
    · omega

def bill (keys : List X) (cost : X → Nat) := (keys.map cost).sum

theorem total (keys : List X) (t : Plan X) (h : ∀ x ∈ keys, valid x t) :
    bill keys (fun x => count x t - 1) ≤ bill keys (fun x => charge x t) := by
  induction keys with
  | nil => simp [bill]
  | cons x xs ih =>
    have hx := copies x t (h x (by simp))
    specialize ih (fun y hy => h y (by simp [hy]))
    simp only [bill, List.map_cons, List.sum_cons] at *
    omega

end LinearMatroid.PoolCuts
