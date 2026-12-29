import LinearMatroid.DirectGaps
import LinearMatroid.InversionMatch

namespace LinearMatroid.PublicBuckets
open InversionMatch

/-- Two balanced lists of capacities, before and after removing labels.
Each survivor count is bounded by the original capacity. -/
theorem overflow (bins : List (Nat × Nat × Nat))
    (ok : ∀ b ∈ bins, b.2.1 ≤ b.1 ∧ b.2.2 ≤ b.1) :
    (bins.map (fun b => b.2.1 - b.2.2)).sum +
    (bins.map (fun b => b.2.2)).sum ≤ (bins.map Prod.fst).sum := by
  induction bins with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨a,h⟩ := List.forall_mem_cons.mp ok
    specialize ih h
    simp only [List.map_cons, List.sum_cons]
    omega

/-- After paying for movement, order loss and the guessed labels,
retain the original partial prediction coefficient. -/
theorem charge (n k var v loss w paid wrong spill : Rat)
    (attain : 1736*n + 10*var + loss ≤ 10000*(paid + wrong + spill) +
      1736*(n-k) + 10*v + w)
    (variance : v ≤ var + spill)
    (shrink : w ≤ loss + k) (nonneg : 0 ≤ spill) :
    1735*k ≤ 10000*(paid + wrong) + 20010*spill := by grind

theorem learn (loss post moved paid holes gap : Rat)
    (gain : 10*moved + loss ≤ 10000*paid + post)
    (pos : 0 ≤ moved)
    (advice : post ≤ holes + gap) :
    loss ≤ 10000*paid + holes + gap := by grind

variable {α : Type} {p q : Order α} {M : Rank α} {x y : α}

/-- Every genuine exchange under *any* stable coarsening touches
the same exceptional set, even if the matroid is chosen afterwards. -/
theorem hit (bucket merge : α → Nat) (bad : α → Prop)
    (agree : ∀ a b, ¬bad a → ¬bad b → p.pos a < p.pos b → bucket a ≤ bucket b)
    (mono : ∀ a b, bucket a ≤ bucket b → merge a ≤ merge b)
    (stable : ∀ a b, merge a ≤ merge b → p.pos a < p.pos b → q.pos a < q.pos b)
    (pair : paired M p q x y) : bad x ∨ bad y := by
  obtain ⟨f,r⟩ := inversion pair
  by_cases hx : bad x
  · exact Or.inl hx
  right
  exact Classical.byContradiction fun hy =>
    Nat.not_lt_of_ge (Nat.le_of_lt (stable x y (mono x y (agree x y hx hy f)) f)) r

end LinearMatroid.PublicBuckets
