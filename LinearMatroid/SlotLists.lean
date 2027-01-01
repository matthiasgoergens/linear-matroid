import LinearMatroid.Exterior
import LinearMatroid.PairTower

/-! Tail cost of two-ended trimming and a triangular certificate of low slot loss. -/
namespace LinearMatroid.SlotLists
open PairTower Exterior
variable {α : Type}

/-- In reverse topological order each surviving column has a coordinate
absent from the span of the exterior and the later list entries. -/
def steps (M : Rank α) (E : Mask α) : List α → Prop
  | [] => True
  | x :: xs => (∃ H, Sub (put E xs) H ∧ up M H x) ∧ steps M E xs

theorem triangularGain (M : Rank α) (E : Mask α) (xs : List α)
    (h : steps M E xs) : M.r (put E xs) = M.r E + xs.length := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    obtain ⟨⟨H, sub, inc⟩, tail⟩ := h
    have := Rank.smaller sub inc
    have := M.step x (put E xs)
    specialize ih tail
    simp only [put,List.length_cons]
    omega

theorem defect (M : Rank α) (E : Mask α) (xs : List α) (d q gain : Nat)
    (h : steps M E xs) (kept : d ≤ xs.length + q)
    (bound : M.r (put E xs) ≤ M.r E + gain) : d - gain ≤ q := by
  have := triangularGain M E xs h
  omega

/-- Each matched pair records its two zero-based positions. -/
def cost (e : Nat × Nat) := min e.1 e.2

def missed (t : Nat) (es : List (Nat × Nat)) :=
  (es.filter fun e => decide (t ≤ e.1 ∧ t ≤ e.2)).length

theorem tail (es : List (Nat × Nat)) (t : Nat) :
    t * missed t es ≤ (es.map cost).sum := by
  induction es with
  | nil => simp [missed]
  | cons e es ih =>
    unfold missed at *
    simp only [List.filter_cons,List.map,List.sum_cons,cost] at *
    split
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      rename_i h
      have := of_decide_eq_true h
      omega
    · omega

theorem transfer (truth slots trimmed : α → List α → Prop) (u : List α)
    (es : List (Nat × Nat)) (t loss : Nat)
    (blocks : dist truth slots u ≤ 2 * loss)
    (lists : dist slots trimmed u ≤ 2 * missed t es) :
    t * dist truth trimmed u ≤ 2 * (t * loss + (es.map cost).sum) := by
  have h := Nat.mul_le_mul_left t
    (Nat.le_trans (triangle truth slots trimmed u) (Nat.add_le_add blocks lists))
  rw [Nat.mul_add, Nat.mul_left_comm t 2 loss, Nat.mul_left_comm t 2 (missed t es)] at h
  have := tail es t
  omega

end LinearMatroid.SlotLists
