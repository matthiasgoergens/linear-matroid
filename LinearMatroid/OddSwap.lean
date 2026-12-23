import LinearMatroid.Decision

/-! Adjacent transpositions change the parity of the moved labels'
ranks but preserve every comparison except between those two labels. -/
namespace LinearMatroid.OddRank
open Offline

theorem swap_parity (a b : IDs) (x y : Nat) (nd : (a ++ x::y::b).Nodup) :
    (a ++ x::y::b).idxOf x % 2 ≠ (a ++ y::x::b).idxOf x % 2 := by
  obtain ⟨_,tail,dis⟩ := List.nodup_append.mp nd
  have nx : x ∉ a := fun hx => dis x hx x (by simp) rfl
  have yx : y ≠ x := by simp at tail; grind
  simp [List.idxOf_append,List.idxOf_cons,nx,yx]
  omega

theorem swap_cmp (a b : IDs) (x y u v : Nat) (nd : (a ++ x::y::b).Nodup)
    (h : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
    ((a ++ x::y::b).idxOf u ≤ (a ++ x::y::b).idxOf v ↔
      (a ++ y::x::b).idxOf u ≤ (a ++ y::x::b).idxOf v) := by
  have xy : x ≠ y := by
    have tail := (List.nodup_append.mp nd).2.1
    simp at tail
    exact tail.1.1
  by_cases hu : u ∈ a
  · have := List.idxOf_lt_length_of_mem hu
    by_cases hv : v ∈ a <;> simp [List.idxOf_append,hu,hv] <;> omega
  by_cases hv : v ∈ a
  · have := List.idxOf_lt_length_of_mem hv
    simp [List.idxOf_append,hu,hv]
    omega
  simp only [List.idxOf_append,hu,hv,ite_false,List.idxOf_cons,beq_iff_eq]
  grind

end LinearMatroid.OddRank
