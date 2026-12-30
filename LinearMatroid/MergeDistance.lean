import LinearMatroid.PriceMerge

/-! Nested cuts give a lower bound on the distance to any basis
dominating a forecast on every surviving prefix. -/
namespace LinearMatroid.MergeDistance
open Classical QuarterReplay
noncomputable section
variable {α : Type}

def strip (D U V : Mask α) : Mask α := fun x => U x ∧ ¬V x ∧ ¬D x

def inside (D U V : Mask α) : Mask α := fun x => V x ∨ (D x ∧ U x)

def Sub (V U : Mask α) := ∀ x, V x → U x

theorem partition (xs : List α) (e : α → Int) (D U V : Mask α) (sub : Sub V U) :
    mass xs e U = mass xs e (inside D U V) + mass xs e (strip D U V) ∧
    mass xs e (diff U D) = mass xs e (diff V D) + mass xs e (strip D U V) := by
  unfold mass diff inside strip
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := sub x
    simp only [List.map_cons,List.sum_cons]
    grind

variable (M : Caps α) (D : Mask α) (c : α → Int)

/-- List the cuts from smallest to largest, starting at V. -/
inductive Chain (valid : Mask (Mask α)) : Mask α → Mask α → Int → Prop where
  | empty (V) : Chain valid V V 0
  | next {V U W z} (h : Chain valid V U z) (sub : Sub U W) (ok : valid W) :
      Chain valid V W (z + mass M.xs c W - M.r (inside D W U))

theorem bound {valid : Mask (Mask α)} {V W : Mask α} {z : Int}
    (cuts : Chain M D c valid V W z) (e : α → Int) (base : M.base e)
    (dom : ∀ U, valid U → mass M.xs c U ≤ mass M.xs e U) :
    z + mass M.xs e (diff V D) ≤ mass M.xs e (diff W D) := by
  induction cuts with
  | empty => simp
  | @next U W z _ sub ok ih =>
    obtain ⟨p,q⟩ := partition M.xs e D W U sub
    have := base.1 (inside D W U)
    have := dom W ok
    omega

end
end LinearMatroid.MergeDistance
