import LinearMatroid.ConeDeletion

/-! A hidden target bin can be used when charging promotions. -/
namespace LinearMatroid.ConeBins
open Classical ConeDeletion
noncomputable section
variable {α : Type}

/-- A short blocker for claims avoiding the earlier bins, augmented by
one shared boundary, blocks all original claims. -/
theorem extend (rows : List (List α)) (bin : α → Nat) (x : α)
    (cheap : α → Prop) (known : α → α → Prop)
    (boundary : List α) (one : boundary.length ≤ 1)
    (earlier : ∀ z, bin z < bin x → ∃ y ∈ boundary, cheap y ∧ known z y)
    (ys : List α) (k : Nat) (len : ys.length ≤ k)
    (block : ∀ u ∈ rows, (∀ z ∈ u, bin x ≤ bin z) →
      ∃ z ∈ u, ∃ y ∈ ys, cheap y ∧ known z y) :
    ∃ l : List α, l.length ≤ k+1 ∧
      ∀ u ∈ rows, ∃ z ∈ u, ∃ y ∈ l, cheap y ∧ known z y := by
  refine ⟨boundary ++ ys, by rw [List.length_append]; omega, ?_⟩
  intro u m
  by_cases h : ∀ z ∈ u, bin x ≤ bin z
  · obtain ⟨z,a,y,b,c⟩ := block u m h
    exact ⟨z,a,y,List.mem_append_right _ b,c⟩
  obtain ⟨z,a,b⟩ : ∃ z ∈ u, bin z < bin x := by
    apply Classical.byContradiction
    intro e
    exact h (fun z a => Nat.le_of_not_lt (fun b => e ⟨z,a,b⟩))
  obtain ⟨y,v,c⟩ := earlier z b
  exact ⟨z,a,y,List.mem_append_left _ v,c⟩

/-- Keep the original forbidden set, even after learning bin boundaries.
Deleting within a bin suffices on every claim avoiding earlier bins. -/
theorem localPromotion (M : Rank α) (A F : Mask α) (x : α) (tail u : List α)
    (bin : α → Nat) (reach : α → α → Prop)
    (mono : ∀ z y, reach z y → bin z ≤ bin y)
    (suffix : ∀ y ∈ tail, bin y ≤ bin x)
    (live : A x) (late : ∀ z ∈ u, bin x ≤ bin z)
    (covers : ∀ y ∈ tail, F y → ∃ z ∈ u, reach z y)
    (cut : ∀ z ∈ u, ∀ y ∈ tail, reach z y → bin z = bin y → ¬A y)
    (win : M.r (fun y => ¬F y) < M.r (add x (fun y => ¬F y))) :
    takeItem M A x tail := by
  apply promote M A F x tail live _ win
  intro y m h
  obtain ⟨z,a,b⟩ := covers y m h
  exact cut z a y m b (Nat.le_antisymm (mono z y b) (Nat.le_trans (suffix y m) (late z a)))

/-- Sum the per-bin sparse subgraph inequality, then charge a whole
bundle of leaves for every retained incidence. -/
theorem volume (bins : List α) (left right edges : α → Nat) (C D : Nat)
    (sparse : ∀ i ∈ bins, edges i ≤ C * (left i + right i)) :
    D * (bins.map edges).sum ≤ D * C * ((bins.map left).sum + (bins.map right).sum) := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  induction bins with
  | nil => simp
  | cons i t ih =>
    have a := sparse i (.head _)
    have b := ih fun j m => sparse j (.tail _ m)
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

end
end LinearMatroid.ConeBins
