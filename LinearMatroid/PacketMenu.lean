import LinearMatroid.TrueWindow

/-! A sampled threshold can be forecast from packet tops without
knowing the weights of all members of the hidden union. -/
namespace LinearMatroid.PacketMenu
open ChainRange RangeUnion AnchorRounds BatchDistance UnsortedAnchors WitnessAnchors Classical
noncomputable section
variable {α ι : Type}

/-- The packet masks here have already been intersected with the sample. -/
def pool (P : ι → Mask α) (chosen : Mask ι) : Mask α :=
  fun x => ∃ i, chosen i ∧ P i x

def above (a : α → Nat) (U : Mask α) (t : Nat) : Mask α :=
  fun x => U x ∧ t < a x

def top (a : α → Nat) (xs : List α) (d : Nat) (U : Mask α) : Mask α :=
  fun x => U x ∧ sizeOfMask (above a U (a x)) xs ≤ d

theorem unionTop (a : α → Nat) (xs : List α) (d : Nat)
    (P : ι → Mask α) (chosen : Mask ι) (x : α)
    (h : top a xs d (pool P chosen) x) :
    pool (fun i => top a xs d (P i)) chosen x := by
  obtain ⟨⟨i,m,v⟩,b⟩ := h
  refine ⟨i,m,v,Nat.le_trans ?_ b⟩
  have sub (z) (u : above a (P i) (a x) z) : above a (pool P chosen) (a x) z :=
    ⟨⟨i,m,u.1⟩,u.2⟩
  clear b
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    have := sub z
    simp only [sizeOfMask,tally] at *
    grind

/-- The highest cheap witness lies among the stored representatives. -/
theorem forecast (a : α → Nat) (xs : List α) (d : Nat)
    (P : ι → Mask α) (chosen : Mask ι) (y z : α)
    (hit : pool P chosen z)
    (last : ∀ w, pool P chosen w → a w < a y → a w ≤ a z)
    (few : sizeOfMask (fun w => pool P chosen w ∧ a y ≤ a w) xs ≤ d) :
    pool (fun i => top a xs d (P i)) chosen z := by
  refine unionTop a xs d P chosen z ⟨hit,Nat.le_trans ?_ few⟩
  clear few
  induction xs with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have := last w
    simp only [sizeOfMask,tally,above] at *
    grind

/-- Propagate every certified lower witness along known comparisons.
The sampled eligibility relation need not itself be transitive. -/
def proxy (p r : Rel α) (a : α → Nat) (xs : List α) (y : α) :=
  push (fun z y => ∃ t, r z t ∧ (t = y ∨ p t y)) (fun _ => 0) a y xs

variable {p r : Rel α} {a d : α → Nat} {xs : List α} {n : Nat}

theorem proxySpec (full : ∀ z, z ∈ xs) (s : Strict p) (A : Input p n a)
    (safe : ∀ z t, r z t → a z ≤ a t) :
    let b := proxy p r a xs
    (∀ x, b x ≤ a x) ∧ (∀ x y, p x y → b x ≤ b y) ∧
      ∀ z t, r z t → a z ≤ b t := by
  let h := fun z y => ∃ t, r z t ∧ (t = y ∨ p t y)
  let b := proxy p r a xs
  have maxKey (x) : b x = 0 ∨ ∃ z, h z x ∧ b x = a z :=
    (spec h (fun _ => 0) a x xs).2.2
  refine ⟨?_,?_,fun z t q => (spec h (fun _ => 0) a t xs).2.1 z (full z) ⟨t,q,.inl rfl⟩⟩
  · intro x
    change b x ≤ a x
    rcases maxKey x with e|⟨z,⟨t,q,l⟩,e⟩
    · omega
    have := safe z t q
    have := A.ord t x
    grind
  intro x y xy
  change b x ≤ b y
  rcases maxKey x with e|⟨z,⟨t,q,l⟩,e⟩
  · omega
  rw [e]
  exact (spec h (fun _ => 0) a y xs).2.1 z (full z)
    ⟨t,q,.inr (l.elim (fun e => e.symm ▸ xy) (fun u => s.tr u xy))⟩

/-- A proxy winner which lost on
the input must have a reversed support comparison without a witness. -/
theorem uncovered (full : ∀ z, z ∈ xs) (s : Strict p) (A : Input p n a)
    (T : Input p n d) (safe : ∀ z t, r z t → a z ≤ a t)
    (M : Rank α) (y : α) (C : Mask α)
    (span : M.r (add y C) ≤ M.r C)
    (won : win M (earlier (key n d (proxy p r a xs))) y) :
    ∃ x, C x ∧ ¬p x y ∧ ∀ z, r z y → a z ≤ a x := by
  obtain ⟨lo,m,h⟩ := proxySpec full s A safe
  let b := proxy p r a xs
  apply Classical.byContradiction
  intro bad
  apply Nat.not_lt_of_ge span
  refine Rank.smaller ?_ won
  intro x cx
  by_cases e : p x y
  · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n (m x y e)) (T.ord x y e)
  by_cases u : b x < b y
  · exact lex u (T.lim x)
  exact (bad ⟨x,cx,e,fun z rz => Nat.le_trans (h z y rz)
    (Nat.le_trans (Nat.le_of_not_gt u) (lo x))⟩).elim

end
end LinearMatroid.PacketMenu
