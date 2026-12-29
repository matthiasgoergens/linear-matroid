import LinearMatroid.TerminalDates

/-! Schedule each column at its last nonprivate row.  An omitted
terminal star can be put back temporarily and decoded from one clock. -/
namespace LinearMatroid.TerminalStars

variable {α : Type}
def first (time id : α → Nat) (u v : α) :=
  time u < time v ∨ (time u = time v ∧ id u ≤ id v)

variable (edge : α → α → Prop) (active : α → Prop)
  (rank time id : α → Nat)

/-- The last active neighbour determines the virtual time. -/
structure Times : Prop where
  bound : ∀ x y, edge x y → active x → rank x ≤ time y
  attains : ∀ y, 0 < time y → ∃ x, edge x y ∧ active x ∧ rank x = time y

/-- An edge out of a closed block has a genuine two-sided separator. -/
theorem crossing (clock : Times edge active rank time)
    (x u z y : α)
    (early : edge x u) (outside : edge x y) (diff : u ≠ y)
    (shared : ∀ a b, edge x a → edge x b → a ≠ b → active x)
    (order : first time id u z) (later : first time id z y)
    (valid : ∀ v, time v < rank v) :
    rank x ≤ time z ∧ time z < rank y := by
  have := clock.bound x u early (shared u y early outside diff)
  have := valid y
  unfold first at *
  omega

/-- The decoder is given the augmented block and its clock winner p.
It does not know whether y was a genuine member. -/
theorem decode (clock : Times edge active rank time)
    (unique : ∀ x u, rank x = rank u → x = u)
    (y z p : α) (price : rank p = time z)
    (tag : active p) (sep : id y ≠ id z)
    (attached : Prop)
    (inside : ¬ attached → first time id y z)
    (later : attached → first time id z y)
    (cap : attached → ∀ x, edge x y → active x → rank x ≤ time z)
    (pos : 0 < time z) :
    attached ↔ edge p y ∧ id z < id y := by
  constructor
  · intro h
    have ord := later h
    unfold first at ord
    obtain ⟨x,e,a,r⟩ := clock.attains y (by omega)
    have := cap h x e a
    have eq : x = p := unique _ _ (by omega)
    exact ⟨eq ▸ e, by omega⟩
  · rintro ⟨e,i⟩
    apply Classical.byContradiction
    intro no
    have ord := inside no
    have := clock.bound p y e tag
    unfold first at ord
    omega

/-- Equal capacities and one-sided forced retention determine the
whole set, including all omissions. -/
theorem saturated [DecidableEq α] (early kept : List α)
    (nd : early.Nodup) (inc : early ⊆ kept)
    (cap : kept.length ≤ early.length) : ∀ y, y ∈ kept ↔ y ∈ early := by
  intro y
  refine ⟨fun hy => ?_, fun h => inc h⟩
  apply Classical.byContradiction
  intro no
  have sub : y :: early ⊆ kept := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact hy
    · exact inc h
  have d : (y::early).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
  have := List.Nodup.length_le_of_subset d sub
  simp only [List.length_cons] at this
  omega

/-- At each level, one early closure spoils at most one copy.
The groups in distinct intact nodes of the level are disjoint. -/
theorem spoiled (h total : Nat) (levels : List (List (Nat × Nat × Nat)))
    (positive : 0 < h) (height : levels.length ≤ h)
    (capacity : ∀ l ∈ levels, (l.map fun p => p.1 * p.2.2).sum ≤ total)
    (limit : ∀ l ∈ levels, ∀ p ∈ l, 4*h*p.2.1 ≤ p.1) :
    4 * (levels.map fun l => (l.map fun p => p.2.1 * p.2.2).sum).sum ≤ total := by
  have each (l : List (Nat × Nat × Nat)) (hl : l ∈ levels) :
      4*h*(l.map fun p => p.2.1 * p.2.2).sum ≤ total := by
    apply Nat.le_trans _ (capacity l hl)
    have step := limit l hl
    clear hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have first := Nat.mul_le_mul_right x.2.2 (step x (.head _))
      rw [Nat.mul_assoc] at first
      have := ih (fun p hp => step p (.tail _ hp))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add first this
  have all (ls : List (List (Nat × Nat × Nat))) (sub : ls ⊆ levels) :
      4*h*(ls.map fun l => (l.map fun p => p.2.1 * p.2.2).sum).sum ≤ ls.length*total := by
    induction ls with
    | nil => simp
    | cons x l ih =>
      have a := each x (sub (.head _))
      have := ih (fun p hp => sub (.tail _ hp))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons]
      rw [Nat.succ_mul l.length total]
      omega
  have e := Nat.le_trans (all levels (fun _ hx => hx)) (Nat.mul_le_mul_right total height)
  rw [Nat.mul_comm 4 h, Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e positive

end LinearMatroid.TerminalStars
