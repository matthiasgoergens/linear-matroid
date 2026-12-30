import LinearMatroid.LocalOrder

/-! The charged comparisons from a shortest augmentation can all
be made in parallel. Lists run in reverse augmentation order. -/
namespace LinearMatroid.AugmentMerge
open LocalOrder
variable {α : Type}

/-- Each pair gives an incumbent and a challenger. -/
def winners (choose : α → α → Bool) (ps : List (α × α)) :=
  ps.map fun p => if choose p.1 p.2 then p.2 else p.1

/-- Each row has a hyperplane containing the unpaired rows and
both possible winners of every earlier pair. -/
inductive Triangular (M : Rank α) (R : Mask α) : List (α × α) → Prop where
  | nil : Triangular M R []
  | cons {d c ps} (F : Mask α) (rows : Sub R F)
      (earlier : ∀ p ∈ ps, F p.1 ∧ F p.2)
      (inc : M.r F < M.r (add d F)) (alt : M.r F < M.r (add c F))
      (tail : Triangular M R ps) : Triangular M R ((d,c)::ps)

theorem simultaneous {M : Rank α} {R : Mask α} {ps : List (α × α)}
    (tri : Triangular M R ps) (choose : α → α → Bool) :
    M.r (pool R allItems (winners choose ps)) = M.r R + ps.length := by
  induction tri with
  | nil =>
    rw [show pool R allItems (winners choose []) = R by
      funext i; simp [pool,seen,winners]]
    simp
  | @cons d c ps F rows earlier inc alt _ ih =>
    let U := pool R allItems (winners choose ps)
    let x := if choose d c then c else d
    have sub : Sub U F := by
      rintro i (r|⟨mem,_⟩)
      · exact rows i r
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
      split <;> first | exact (earlier p h).1 | exact (earlier p h).2
    have gain : M.r U < M.r (add x U) := by
      apply Rank.smaller sub
      unfold x
      split <;> assumption
    have eq : pool R allItems (winners choose ((d,c)::ps)) = add x U := by
      funext i
      simp only [winners,List.map_cons,pool,seen,allItems,add,U,x,List.mem_cons]
      grind
    rw [eq,List.length_cons]
    have := M.step x U
    change M.r U = _ at ih
    omega

/-- A shortcut would save at least one charge. -/
theorem noShortcut (before middle after : Nat)
    (mincost : before + 1 + middle + 1 + after ≤ before + 1 + after) :
    False := by omega

end LinearMatroid.AugmentMerge
