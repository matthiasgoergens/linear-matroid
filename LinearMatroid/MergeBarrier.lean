import LinearMatroid.QuarterReplay

/-! At a leaf that dominates the proposal, a tight pair cannot be
separated by any tight cut. This recovers each omitted swap's partner. -/
namespace LinearMatroid.MergeBarrier
open Classical QuarterReplay
noncomputable section
variable {α : Type}

def tight (xs : List α) (c : α → Int) (I : Mask α) :=
  mass xs c I = 0

theorem intersect {xs : List α} {c : α → Int} {valid : Mask (Mask α)}
    (lower : ∀ I, valid I → 0 ≤ mass xs c I)
    (closed : ∀ I J, valid I → valid J → valid (meet I J) ∧ valid (join I J))
    {I J : Mask α} (i : valid I) (j : valid J)
    (a : tight xs c I) (b : tight xs c J) : tight xs c (meet I J) := by
  obtain ⟨m,u⟩ := closed I J i j
  have := lower _ m
  have := lower _ u
  obtain ⟨e,f⟩ := QuarterReplay.split xs c I J
  unfold tight at *
  omega

theorem single {xs : List α} (c : α → Int) (z : α) (nd : xs.Nodup)
    (mem : z ∈ xs) : mass xs c (fun x => x = z) = c z := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [mass,List.map_cons,List.sum_cons]
    by_cases h : x = z
    · subst x
      have zero : mass xs c (fun a => a = z) = 0 := by
        clear ih tail mem nd
        induction xs with
        | nil => simp [mass]
        | cons a xs ih =>
          simp only [List.mem_cons,not_or] at fresh
          simp [mass] at ih ⊢
          rw [ite_eq_right (Ne.symm fresh.1),ih fresh.2]; simp
      unfold mass at zero
      simp [zero]
    · simp only [List.mem_cons] at mem
      specialize ih tail (by grind)
      unfold mass at ih
      simp [h,ih]

theorem pair {xs : List α} {c : α → Int} {valid : Mask (Mask α)}
    (lower : ∀ I, valid I → 0 ≤ mass xs c I)
    (closed : ∀ I J, valid I → valid J → valid (meet I J) ∧ valid (join I J))
    {I J K : Mask α} (i : valid I) (j : valid J) (k : valid K)
    (a : tight xs c I) (b : tight xs c J) (d : tight xs c K)
    (x y : α) (step : ∀ z, diff J I z ↔ z = x ∨ z = y)
    (nd : xs.Nodup) (mx : x ∈ xs) (my : y ∈ xs)
    (cx : c x ≠ 0) (cy : c y ≠ 0) : K x ↔ K y := by
  have left := intersect lower closed i k a d
  have right := intersect lower closed j k b d
  have zero : mass xs c (diff (meet J K) (meet I K)) = 0 := by
    have := (QuarterReplay.split xs c (meet J K) (meet I K)).1
    have eq : meet (meet J K) (meet I K) = meet (meet I K) J := by
      funext z; unfold meet; grind
    rw [eq] at this
    have both := intersect lower closed (closed I K i k).1 j left b
    unfold tight at *
    omega
  unfold diff at step
  constructor
  · intro h
    apply Classical.byContradiction
    intro miss
    have eq : diff (meet J K) (meet I K) = fun z => z = x := by
      funext z; specialize step z; unfold diff meet; grind
    rw [eq,single c x nd mx] at zero
    exact cx zero
  · intro h
    apply Classical.byContradiction
    intro miss
    have eq : diff (meet J K) (meet I K) = fun z => z = y := by
      funext z; specialize step z; unfold diff meet; grind
    rw [eq,single c y nd my] at zero
    exact cy zero

end
end LinearMatroid.MergeBarrier
