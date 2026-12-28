import LinearMatroid.PacketShift

/-! Local proof obligations for CLONE_BATCH.md. -/
namespace LinearMatroid.CloneBatch
open PacketShift
variable {V : Type}

/-- An anchor from the first true loser through just before z
rules out a false win at z. -/
theorem anchor (P : V → V → Prop) (w v t : V → Nat)
    (ew : Extends P w) (ev : Extends P v) (sw : Strict w) (sv : Strict v)
    (advance : ∀ u, t u ≤ 2 * w u + 2)
    (ordered : ∀ i j, t i < t j → v i < v j)
    (win : V → (V → Prop) → Prop) (x a z : V)
    (packet : ∀ u, Extends P u → Strict u → u x < u z →
      win z (fun i => u i < u z) → win x (fun i => u i < u x))
    (lost : ¬win x (fun i => w i < w x))
    (xa : w x ≤ w a) (az : 2 * w a + 2 < t z) :
    ¬win z (fun i => v i < v z) := by
  intro won
  apply lost
  apply transfer P w v ew ev sw sv x z _ win packet won
  intro i hi
  apply ordered
  have := advance i
  omega

/-- The discarded tails of a surviving reversed exchange
would form a rectangle invisible to the batch. -/
theorem rectangle (w v : V → Nat) (A B : V → Prop) (x y : V)
    (hit : ∃ i j, A i ∧ B j ∧ (w i < w j → v i < v j))
    (exchange : ∀ i j, A i → B j → w i < w j)
    (last : ∀ i, A i → v x ≤ v i)
    (first : ∀ j, B j → v j ≤ v y) :
    ¬ v y < v x := by
  obtain ⟨i,j,hi,hj,f⟩ := hit
  have := f (exchange i j hi hj)
  have := last i hi
  have := first j hj
  omega

/-- In a uniform block place queried left endpoints first.
Left ranks run from zero to b-1 in their common order. -/
def left (b h i : Nat) := if i < h then i else b+i
def right (h j : Nat) := h+j

theorem hidden (b h i j : Nat) (iB : i < b) (jh : j < b) :
    (left b h i < right h j ↔ i < h) ∧
    (left b h i < b ↔ i < h) := by
  unfold left right
  split <;> omega

theorem sameLeft (b h i j : Nat) :
    left b h i < left b h j ↔ i < j := by
  unfold left
  split <;> split <;> omega

/-- Whole packet contraction scales the rank difference. -/
theorem scaled (b before after d : Nat) (h : after = before + d) :
    b * after - b * before = b * d := by
  rw [h,Nat.mul_add]
  omega

end LinearMatroid.CloneBatch
