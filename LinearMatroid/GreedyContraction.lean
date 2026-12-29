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


/-- The projected mass captured by H is bounded by the rank of H
in the contraction, with equality when H is processed first. -/
theorem profile (M : Rank α) (C A H : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (ha : Sub H A) :
    M.r C + tally (fun x t => H x ∧ pick M C A x t) xs ≤ M.r (Freeze.join C H) := by
  have bound : tally (fun x t => H x ∧ pick M C A x t) xs ≤ tally (pick M C H) xs := by
    clear full
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have imp : H x ∧ pick M C A x t → pick M C H x t :=
        fun p => ⟨p.1, Rank.smaller (fun y h =>
          Or.imp id (fun a => ⟨a.1, ha y a.2⟩) h) p.2.2⟩
      simp only [tally]
      split <;> split <;> first | omega | grind
  have e : pool C H xs = Freeze.join C H := by
    funext x
    simp [pool,Freeze.join,seen,full]
  have h := total M C H xs
  rw [e] at h
  omega

theorem prefixProfile (M : Rank α) (C A H : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (ha : Sub H A)
    (first : xs.Pairwise (fun x y => H x → H y)) :
    M.r C + tally (fun x t => H x ∧ pick M C A x t) xs = M.r (Freeze.join C H) := by
  have e : pool C H xs = Freeze.join C H := by
    funext x
    simp [pool,Freeze.join,seen,full]
  rw [← e, ← total]
  congr 1
  clear e full
  induction xs with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp first
    simp only [tally, ih tail]
    by_cases hx : H x
    · have eq : pool C A t = pool C H t := by
        funext y
        exact propext ⟨Or.imp id (fun u => ⟨u.1, head y u.1 hx⟩),
          Or.imp id (fun u => ⟨u.1, ha y u.2⟩)⟩
      simp [pick, hx, ha x hx, eq]
    · simp [pick, hx]

end
end LinearMatroid.GreedyContraction
