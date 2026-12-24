import LinearMatroid.ThresholdList

/-! Hall inequalities on the restriction to the union of two bases. -/
namespace LinearMatroid.ExchangePacking
open Classical SharedSample LocalOrder ThresholdList
noncomputable section
variable {α : Type}

/-- If a tested outsider wins, some member of its spanning support
in the sample is more expensive. The list runs expensive first. -/
theorem neighbor (M : Rank α) (B S : Mask α) (support : α → Mask α)
    (ins : ∀ x b, support x b → B b)
    (span : ∀ x, M.r (add x (support x)) ≤ M.r (support x))
    (x : α) (t : List α) (v : violates M B S x t) :
    ∃ b, S b ∧ support x b ∧ b ∉ t := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_lt_of_ge (span x)
  refine Rank.smaller ?_ v.2.2
  intro b hb
  by_cases s : S b
  · have m : b ∈ t := Classical.byContradiction fun h => no ⟨b,s,hb,h⟩
    exact Or.inr ⟨m,Or.inl ⟨ins x b hb,s⟩⟩
  exact Or.inl ⟨ins x b hb,s⟩

/-- B is the first basis. In the order xs the second basis contains
all labels outside B (restrict first to the union). S is any subset
of the first-only labels. Take support x to be its fundamental support. -/
theorem hall (M : Rank α) (B S : Mask α) (support : α → Mask α)
    (ins : ∀ x b, support x b → B b)
    (span : ∀ x, M.r (add x (support x)) ≤ M.r (support x))
    (xs : List α) (full : ∀ x, x ∈ xs)
    (basis : M.r (frozen B S) + sizeOfMask (fun y => B y ∧ S y) xs =
      M.r allItems)
    (lost : ∀ x t, (∃ l, xs = l ++ x::t) → S x → B x ∧ ¬takeItem M allItems x t) :
    sizeOfMask S xs ≤
      tally (fun x t => ¬B x ∧ ∃ b, S b ∧ support x b ∧ b ∉ t) xs := by
  have h := witnesses M B S xs full basis
  have l (ys : List α) (tail : ∃ u, xs = u ++ ys) :
      sizeOfMask S ys ≤ tally (fun x t => S x ∧ B x ∧ ¬takeItem M allItems x t) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨u,e⟩ := tail
      have a := lost x t ⟨u,e⟩
      have b := ih ⟨u++[x],by simp [e]⟩
      simp only [sizeOfMask,tally] at b ⊢
      grind
  apply Nat.le_trans (Nat.le_trans (l xs ⟨[],rfl⟩) h)
  clear h l lost basis full
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have z (v : violates M B S x t) :
        ¬B x ∧ ∃ b, S b ∧ support x b ∧ b ∉ t :=
      ⟨v.1,neighbor M B S support ins span x t v⟩
    rw [tally,tally]
    split <;> split <;> grind

end
variable {α : Type}

/-- Double counting for weighted graph tests. Cost on an edge may
be its entropy increment, or one occurrence in a matching. -/
def bill (xs : List α) (f : α → Nat) := (xs.map f).sum
def load (ds : List (α → Nat)) (e : α) := (ds.map (fun d => d e)).sum

theorem count (xs : List α) (w : α → Nat) (ds : List (α → Nat)) :
    bill xs (fun e => w e * load ds e) =
      (ds.map (fun d => bill xs (fun e => w e * d e))).sum := by
  induction ds with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [bill,load] at *; exact ih
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [bill,List.map_cons,List.sum_cons,load,Nat.mul_add] at *
      omega

/-- Every edge of the selected graph has load at least t. Take w to
be the chain rule increments in a common order with this graph first. -/
theorem cover (xs : List α) (w : α → Nat) (ds : List (α → Nat)) (t : Nat)
    (heavy : ∀ e ∈ xs, t ≤ load ds e) :
    t * bill xs w ≤ (ds.map (fun d => bill xs (fun e => w e * d e))).sum := by
  rw [← count]
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    have h := ih fun e he => heavy e (by simp [he])
    have a := Nat.mul_le_mul_right (w x) (heavy x (by simp))
    rw [Nat.mul_comm (load ds x)] at a
    simp only [bill,List.map_cons,List.sum_cons,Nat.mul_add] at h ⊢
    omega

/-- All pairs reversed by two orders agreeing on the selected graph
are light. In particular this applies to any chosen matching. -/
theorem avoid (xs : List α) (ds : List (α → Nat)) (t : Nat)
    (light : ∀ e ∈ xs, load ds e ≤ t) :
    (ds.map (fun d => bill xs (fun e => 1 * d e))).sum ≤ xs.length * t := by
  rw [← count]
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    have h := ih fun e he => light e (by simp [he])
    have a := light x (by simp)
    simp only [bill,List.map_cons,List.sum_cons,Nat.one_mul,List.length_cons,
      Nat.add_mul] at h ⊢
    omega

end LinearMatroid.ExchangePacking
