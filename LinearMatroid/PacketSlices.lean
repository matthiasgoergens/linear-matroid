import LinearMatroid.DotLayers

/-! Multiple dots in one packet spend distinct units of slice connectivity. -/
namespace LinearMatroid.PacketSlices
open InversionMatch Freeze DotLayers
variable {α : Type} {M : Rank α} {p q : Order α} {x y : α}
variable {S T Y : Mask α}

/-- S contains the previously contracted labels and earlier outside rows.
    All other predecessors and the target belong to the inside part Y. -/
theorem drop (xs : List α) (full : ∀ a, a ∈ xs) (d : dot M p q x y)
    (before : Sub S (rect p q x (q.pos y)))
    (inside : Sub (add y (rect p q x (q.pos y))) (join S Y)) :
    gap M Y (add x S) < gap M Y S := by
  have inc := Rank.smaller before d.1
  have flat : ¬ M.r (join S Y) < M.r (add x (join S Y)) := by
    intro h
    have a := Rank.smaller inside h
    apply d.2
    unfold live
    rw [nextRect]
    exact a
  unfold gap
  rw [show join (add x S) Y = add x (join S Y) by
    funext z; simp [join,add,or_assoc]]
  have le := HiddenHierarchy.mono M xs full (A := add x S) (B := join (add x S) Y) (fun _ => Or.inl)
  rw [show join (add x S) Y = add x (join S Y) by funext z; simp [join,add,or_assoc]] at le
  omega

/-- A subsequence of rows, with arbitrary skipped rows between successive dots. -/
inductive Rows (M : Rank α) (p q : Order α) (Y T : Mask α) : Mask α → Nat → Prop
  | done {S : Mask α} (endSub : Sub S T) : Rows M p q Y T S 0
  | step {S U : Mask α} {x y : α} {k : Nat} (skip : Sub S U) (d : dot M p q x y)
      (lo : Sub U (rect p q x (q.pos y)))
      (hi : Sub (add y (rect p q x (q.pos y))) (join U Y))
      (rest : Rows M p q Y T (add x U) k) : Rows M p q Y T S (k+1)

theorem budget (xs : List α) (full : ∀ a, a ∈ xs) {k : Nat}
    (chain : Rows M p q Y T S k) :
    k + gap M Y T ≤ gap M Y S := by
  induction chain with
  | done sub => simpa using anti (M := M) xs full Y sub
  | step skip d lo hi _ ih =>
    have := anti (M := M) xs full Y skip
    have := drop xs full d lo hi
    omega

end LinearMatroid.PacketSlices
