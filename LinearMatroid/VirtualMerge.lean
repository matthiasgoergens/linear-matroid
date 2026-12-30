import LinearMatroid.MergeDistance

/-! Counting insertions in one order when both the lower and the
upper constraints on the accumulated count are given. -/
namespace LinearMatroid.VirtualMerge

structure Cut where
  lo : Int
  hi : Int
  d : Int

def Cut.clamp (s : Cut) (z : Int) := min s.hi (max z s.lo)

def price (u v : Int) := max 0 (v-u)

/-- The new height plus the change in reference count gives a bit. -/
theorem bit (s t : Cut) (z : Int) (fit : s.lo ≤ z ∧ z ≤ s.hi)
    (valid : t.lo ≤ t.hi)
    (ref : 0 ≤ t.d - s.d ∧ t.d - s.d ≤ 1)
    (lower : t.lo + t.d ≤ s.lo + s.d + 1)
    (upper : s.hi + s.d ≤ t.hi + t.d) :
    t.lo ≤ t.clamp z ∧ t.clamp z ≤ t.hi ∧
    (t.clamp z + t.d - (z+s.d) = 0 ∨ t.clamp z + t.d - (z+s.d) = 1) ∧
    (price z (t.clamp z) = 1 ↔
      t.d = s.d ∧ t.clamp z + t.d - (z+s.d) = 1) := by
  unfold Cut.clamp price
  omega

def scan (z : Int) : List Cut → Int
  | [] => 0
  | t::ts => price z (t.clamp z) + scan (t.clamp z) ts

inductive Feasible : Int → List Cut → Int → Prop where
  | nil (z) : Feasible z [] 0
  | cons {z y c t ts} (l : Cut.lo t ≤ y) (h : y ≤ t.hi)
      (rest : Feasible y ts c) : Feasible z (t::ts) (price z y + c)

theorem realise (z : Int) (ts : List Cut) (h : ∀ t ∈ ts, t.lo ≤ t.hi) :
    Feasible z ts (scan z ts) := by
  induction ts generalizing z with
  | nil => exact .nil _
  | cons t ts ih =>
    rw [scan]
    have := h t (by simp)
    exact .cons (by unfold Cut.clamp; omega) (by unfold Cut.clamp; omega)
      (ih _ (fun a ha => h a (by simp [ha])))

/-- Even if the other path starts higher, it saves at most its head start. -/
theorem optimal {y : Int} {ts : List Cut} {c : Int} (path : Feasible y ts c)
    (z : Int) : scan z ts ≤ price z y + c := by
  induction path generalizing z with
  | nil => simp [scan,price]; omega
  | @cons a b c t ts l h _ ih =>
    rw [scan]
    specialize ih (t.clamp z)
    unfold Cut.clamp price at *
    omega

/-- For nested cuts V ⊆ K ⊆ U, the rank of K plus the reference
labels of U outside K contributes exactly the height at K. -/
theorem strip (upper lower dk du : Int) :
    lower - (upper + (du-dk)) = (lower-du) - (upper-dk) := by omega

end LinearMatroid.VirtualMerge
