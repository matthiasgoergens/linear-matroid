import LinearMatroid.AtomWindows

/-! Lift a partial contraction to a block of public dummies.
The old prices can be restricted to the moving hidden coordinates. -/
namespace LinearMatroid.AtomSlices
open BlockPilot SplitWidth Classical
noncomputable section
variable {α β : Type}

/-- A is the contracted part of one block. Y is any retained subset
of the dummies. The second visible argument uses all of A.
J is the basis chosen among the dummies, evaluated by intersection. -/
theorem dummy (F : Mask α → Mask β → Int)
    (sub : ∀ X Y z t, F (meet X Y) (meet z t) +
        F (SplitWidth.join X Y) (SplitWidth.join z t) ≤ F X z + F Y t)
    (A X : Mask α) (s t : Mask β) (up : le s t)
    (old live chosen : Int) (price : Mask β → Int)
    (tight : F A s = old + price s)
    (support : old + live + price t ≤ F (SplitWidth.join A X) t)
    (independent : chosen ≤ F (meet A X) s) :
    chosen + live + (price t - price s) ≤ F X t := by
  have h := sub A X s t
  have a : meet s t = s := by funext j; specialize up j; unfold meet; grind
  have b : SplitWidth.join s t = t := by funext j; specialize up j; unfold SplitWidth.join; grind
  rw [a,b] at h
  omega

/-- At the lower boundary the restricted price starts at zero.
For any set between the boundaries, its difference from the lower
price is exactly the sum over the coordinates that are free. -/
theorem restrictPrice (bits : List β) (w : β → Int) (s z t : Mask β)
    (a : le s z) (b : le z t) :
    price w bits z - price w bits s =
      price w (bits.filter (fun j => decide (t j ∧ ¬ s j))) z := by
  induction bits with
  | nil => simp [price]
  | cons i bits ih =>
    have := a i
    have := b i
    simp only [price,List.filter_cons,List.map_cons,List.sum_cons] at ih ⊢
    by_cases x : s i <;> by_cases y : z i <;> by_cases v : t i <;>
      simp [x,y,v] <;> first | omega | grind

/-- Cost of a collection of disjoint slices under an arbitrary
nonnegative integer envelope, including upper rational approximations
to the Euclidean column norms in common units. -/
theorem partition (bits : List β) (w : β → Int)
    (s z t : Mask β) (a : le s z) (b : le z t) :
    price w (bits.filter (fun j => decide (z j ∧ ¬ s j))) z +
    price w (bits.filter (fun j => decide (t j ∧ ¬ z j))) t =
    price w (bits.filter (fun j => decide (t j ∧ ¬ s j))) t := by
  have az : le s t := fun j h => b j (a j h)
  rw [← restrictPrice bits w s z z a (fun _ h => h),
      ← restrictPrice bits w z t t b (fun _ h => h),
      ← restrictPrice bits w s t t az (fun _ h => h)]
  omega

end
end LinearMatroid.AtomSlices
