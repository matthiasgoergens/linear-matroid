import LinearMatroid.TerminalCost

namespace LinearMatroid.Runnable.TerminalPartition

/-- Size of the unanchored initial interval. -/
def before (w : Nat → Nat) (a E : List Nat) :=
  (E.filter fun y => anchorRank w a y == 0).length

variable {w : Nat → Nat} {x : Nat} {a E : List Nat}

private theorem rank_zero (lo : ∀ y ∈ E, w x < w y) (sub : a ⊆ E) :
    anchorRank w a x = 0 := by
  have h : a.filter (fun y => decide (w y ≤ w x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    simp [Nat.not_le_of_lt (lo y (sub hy))]
  simp [anchorRank,h]

theorem before_skip (lo : ∀ y ∈ E, w x < w y) (sub : a ⊆ E) :
    before w a (x :: E) = 1 + before w a E := by
  simp [before, rank_zero lo sub, Nat.add_comm]

theorem before_hit (lo : ∀ y ∈ E, w x < w y) (a : List Nat) :
    before w (x :: a) (x :: E) = 0 := by
  have h : (x :: E).filter (fun y => anchorRank w (x :: a) y == 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    have le : w x ≤ w y := by
      rcases List.mem_cons.mp hy with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_of_lt (lo y h)
    simp [anchorRank, le]
  simp only [before, h, List.length_nil]

private theorem sum_add (f g : Nat → Nat) (L : List Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem indicators (p : Nat → Bool) (L : List Nat) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases p' : p x <;> simp [p',ih,Nat.add_comm]

theorem collision_step (lo : ∀ y ∈ E, w x < w y) (sub : a ⊆ E) :
    collisions w a (x :: E) = collisions w a E + 1 + 2 * before w a E := by
  have first : bucket w a (x :: E) x = before w a E + 1 := by
    simp [bucket,before,rank_zero lo sub]
    congr 1
    apply List.filter_congr
    intro y _
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,eq_comm]
  let p := fun y => anchorRank w a y == 0
  have more : bucket w a (x :: E) =
      fun y => bucket w a E y + (if p y then 1 else 0) := by
    funext y
    by_cases h : anchorRank w a y = 0 <;>
      simp [bucket,p,rank_zero lo sub,h]
  unfold collisions
  rw [List.map_cons,List.sum_cons,first,more,sum_add,indicators]
  change before w a E + 1 + (_ + before w a E) = _
  omega

theorem collision_hit (lo : ∀ y ∈ E, w x < w y) (a : List Nat) :
    collisions w (x :: a) (x :: E) = collisions w a (x :: E) := by
  have step (y) (hy : y ∈ x :: E) :
      anchorRank w (x :: a) y = anchorRank w a y + 1 := by
    have le : w x ≤ w y := by
      rcases List.mem_cons.mp hy with rfl|h
      · exact Nat.le_refl _
      exact Nat.le_of_lt (lo y h)
    simp [anchorRank,le]
  unfold collisions
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro y hy
  unfold bucket
  apply congrArg List.length
  apply List.filter_congr
  intro z hz
  simp [step y hy,step z hz]

end LinearMatroid.Runnable.TerminalPartition
