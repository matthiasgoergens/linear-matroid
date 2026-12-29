import LinearMatroid.BlockGuard

/-! A common order and arbitrary overlapping cutoffs. Each charged
target is wrong itself or has a distinct wrong donor in a block. -/
namespace LinearMatroid.BlockCells
open PacketSplice SwapComponents
variable {α ι γ : Type} {p : α → α → Prop}

/-- Protect all predecessors later than the donor clock by keeping
their cells out of the list of restored labels. -/
theorem keep {w t : α → Nat} (cell : α → γ) (mark : γ → Prop)
    (xs : List α) (out : ∀ z ∈ xs, ¬mark (cell z))
    (y : α) (hit : ∀ z, z = y ∨ p z y → t y < w z → mark (cell z)) :
    liftTime p w t xs y = t y := by
  refine Nat.le_antisymm (upper p w t xs y _ (Nat.le_refl _) ?_) (bounds p w t xs y).1
  intro z mem rel
  exact Nat.le_of_not_gt (fun h => out z mem (hit z rel h))

/-- Once the marks are fixed the order is independent of the cutoffs.
The second disjunct always names a donor from the supplied assignment. -/
theorem charge {n : Nat} {id w t : α → Nat} (M : Rank α)
    (cap : ∀ z, id z < n) (base : valid p id)
    (actual : valid p w) (tr : ∀ a b c, p a b → p b c → p a c)
    (high : ∀ z, t z ≤ w z) (mono : ∀ a b, p a b → t a ≤ t b)
    (B : ι → Mask α) (xs : List α) :
    ∃ u, valid p u ∧ (∀ x ∈ xs, ∀ z ∈ xs, w x < w z → u x < u z) ∧
      ∀ (cut : ι → Nat) (x : α), x ∈ xs → ¬win M w x →
      ∀ (donor : ι → α), (∀ i, B i x →
        B i (donor i) ∧ win M (key n id t) (donor i) ∧
        w x < t (donor i) ∧ liftTime p w t xs (donor i) = t (donor i)) →
      let accept := fun z => ∀ i, B i z → u z ≤ cut i
      (accept x ∧ ¬win M u x) ∨
      ∃ i, B i x ∧ win M u (donor i) ∧ ¬accept (donor i) := by
  let s := liftTime p w t xs
  have lo (z : α) : t z ≤ s z := (bounds p w t xs z).1
  have hi (z : α) : s z ≤ w z := by
    apply upper _ _ _ _ _ _ (high z)
    intro a _ e
    exact e.elim (fun h => Nat.le_of_eq (congrArg w h)) (fun h => Nat.le_of_lt (actual.2 _ _ h))
  have eq (x : α) (h : x ∈ xs) : s x = w x :=
    Nat.le_antisymm (hi x) ((bounds p w t xs x).2 x h (.inl rfl))
  refine ⟨key n id s, legal cap base s (monotone p w t xs tr mono), ?_, ?_⟩
  · intro x hx z hz l
    exact (lt cap s x z).mpr (.inl (by rwa [eq x hx, eq z hz]))
  intro cut x hx lost donor h
  dsimp only
  by_cases acc : ∀ i, B i x → key n id s x ≤ cut i
  · refine .inl ⟨acc, ?_⟩
    intro yes
    apply lost
    apply Rank.smaller (B := fun z => key n id s z < key n id s x) _ yes
    intro z hz
    exact (lt cap s z x).mpr (.inl (by rw [eq x hx]; exact Nat.lt_of_le_of_lt (hi z) hz))
  · right
    obtain ⟨i, bx, bad⟩ : ∃ i, B i x ∧ ¬ key n id s x ≤ cut i := by
      apply Classical.byContradiction
      intro no
      exact acc fun i b => Classical.byContradiction fun e => no ⟨i,b,e⟩
    obtain ⟨by',won,sep,kept⟩ := h i bx
    obtain ⟨before,_,wins⟩ := simultaneous cap lo hi x (donor i) (eq x hx) kept sep lost won
    exact ⟨i,bx,wins,fun ok => bad (Nat.le_trans (Nat.le_of_lt before) (ok i by'))⟩

/-- A queue of unassigned targets grows only when all its entries are
forbidden by the current chunk or the donor's protected cells. -/
theorem queue (q chunk k b used : Nat)
    (bound : q ≤ chunk + k*b) (binary : used ≤ 1) (live : used ≤ q)
    (blocked : used = 0 → q + 1 ≤ chunk + k*b) :
    q - used + 1 ≤ chunk + k*b := by omega

end LinearMatroid.BlockCells
