import LinearMatroid.RankPath

/-! An auxiliary priority redraw moves at most one selected packet.
Use the rank axioms for both the priority selector and the target. -/
namespace LinearMatroid.GreedyContraction
open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- When a priority improves, every other element that still wins
had already won. Predecessor masks suffice for this claim. -/
theorem earlier (M : Rank α) (x : α) (old new : α → Mask α)
    (grow : ∀ y, y ≠ x → Sub (old y) (new y))
    (y : α) (ne : y ≠ x)
    (win : M.r (new y) < M.r (add y (new y))) :
    M.r (old y) < M.r (add y (old y)) :=
  Rank.smaller (grow y ne) win

def size (S : Mask α) (xs : List α) := tally (fun y _ => S y) xs

/-- Equal-size outputs can differ only by a single swap, and a
change requires the redrawn element to enter. -/
theorem redraw (x : α) (old new : Mask α) (xs : List α) (nd : xs.Nodup)
    (eq : size old xs = size new xs)
    (only : ∀ y, new y → ¬ old y → y = x) :
    size (fun y => old y ∧ ¬ new y) xs ≤
      if new x ∧ ¬ old x then 1 else 0 := by
  have bound : size (fun y => old y ∧ ¬ new y) xs + size new xs ≤
      size old xs + (if x ∈ xs ∧ new x ∧ ¬ old x then 1 else 0) := by
    clear eq
    unfold size
    induction xs with
    | nil => simp [tally]
    | cons y ys ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      specialize ih tail
      have := only y
      simp only [tally,List.mem_cons] at *
      grind
  grind

/-- A winner that appears after a redraw is certified by releasing
the deleted packet alone, even if its replacement overlaps it. -/
theorem release (M : Rank α) (A D : Mask α) (gone added : Mask α)
    (x : α) (t : List α)
    (yes : pick M (Freeze.join D added) A x t)
    (no : ¬ pick M (Freeze.join D gone) A x t) :
    RankPath.fresh M A (Freeze.join D gone) D x t :=
  RankPath.redraw M A _ (fun _ h => .inl h) x t yes no

/-- A contraction can change at most its rank drop many winners. -/
theorem charge (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {C D E A : Mask α} (dc : Sub D C) (ca : Sub C A) (de : Sub D E) :
    M.r D + tally (RankPath.fresh M A C E) xs ≤ M.r C := by
  have sub : tally (RankPath.fresh M A C E) xs ≤ tally (RankPath.fresh M A C D) xs := by
    clear full
    induction xs with
    | nil => simp [tally]
    | cons x t ih =>
      have h : RankPath.fresh M A C E x t → RankPath.fresh M A C D x t :=
        fun h => RankPath.redraw M A C de x t h.1 h.2
      simp only [tally]
      split <;> split <;> first | omega | grind
  have := RankPath.payout M xs full dc ca
  omega

/-- Every proposed residual H obeys every rank constraint up to
the number of its elements missing from the realised completion F. -/
theorem overload (xs : List α) (C F H S : Mask α) (r : Nat)
    (fits : size (fun y => C y ∧ S y) xs + size (fun y => F y ∧ S y) xs ≤ r) :
    size (fun y => C y ∧ S y) xs + size (fun y => H y ∧ S y) xs ≤
      r + size (fun y => H y ∧ ¬ F y) xs := by
  suffices aux : size (fun y => H y ∧ S y) xs ≤
      size (fun y => F y ∧ S y) xs + size (fun y => H y ∧ ¬ F y) xs by omega
  clear fits
  unfold size
  induction xs with
  | nil => simp [tally]
  | cons x t ih => simp only [tally]; grind

end
end LinearMatroid.GreedyContraction
