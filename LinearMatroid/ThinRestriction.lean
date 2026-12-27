import LinearMatroid.LocalOrder

/-! Removing predicted winners after deleting their exceptions.
Lists are dearest first. Only actual cheaper tails are tested. -/
namespace LinearMatroid.ThinRestriction
open Classical LocalOrder
noncomputable section
variable {α : Type}

def atTail (l : List α) (x : α) (t : List α) := ∃ pre, l = pre ++ x :: t

theorem counts (M : Rank α) (I X : Mask α) (l : List α)
    (apart : ∀ y, I y → ¬ X y)
    (good : ∀ y t, atTail l y t → I y → takeItem M (fun z => I z ∨ X z) y t) :
    sizeOfMask I l + tally (fun x t => X x ∧ takeItem M (fun z => I z ∨ X z) x t) l =
      tally (takeItem M (fun z => I z ∨ X z)) l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have tail := ih (fun y u ⟨p,e⟩ => good y u ⟨x::p, by simp [e]⟩)
    have a := good x t ⟨[],rfl⟩
    have b := apart x
    have c : takeItem M (fun z => I z ∨ X z) x t → I x ∨ X x := fun g => g.1
    simp only [sizeOfMask,tally] at *
    split <;> split <;> split <;> grind

theorem equalBits (P Q : α → List α → Prop) (l : List α)
    (subset : ∀ y t, Q y t → P y t) (eq : tally P l = tally Q l) :
    ∀ y t, atTail l y t → P y t → Q y t := by
  have le (s : List α) : tally Q s ≤ tally P s := by
    induction s with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      rw [tally,tally]; have := subset x t
      split <;> split <;> grind
  induction l with
  | nil => simp [atTail]
  | cons x t ih =>
    have same : (P x t ↔ Q x t) ∧ tally P t = tally Q t := by
      have := subset x t
      have := le t
      rw [tally,tally] at eq
      split at eq <;> split at eq <;> grind
    rintro y s ⟨p,e⟩
    cases p with
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact same.1.mp
    | cons a p =>
      simp at e
      exact ih same.2 y s ⟨p,e.2⟩

theorem transfer (M : Rank α) (I X : Mask α) (l : List α)
    (apart : ∀ y, I y → ¬ X y)
    (occurs : ∀ y, I y → y ∈ l)
    (indep : M.r I = sizeOfMask I l)
    (good : ∀ y t, atTail l y t → I y → takeItem M (fun z => I z ∨ X z) y t)
    (x : α) (t : List α) (pos : atTail l x t) (mem : X x)
    (wins : takeItem M allItems x t) : pick M I X x t := by
  let A := fun y => I y ∨ X y
  have subset : ∀ y s, pick M I X y s → X y ∧ takeItem M A y s := by
    intro y s h
    refine ⟨h.1,.inr h.1,Rank.smaller ?_ h.2⟩
    intro z a
    exact a.2.imp_right (fun b => ⟨a.1,b⟩)
  have eq : pool I X l = seen A l := by
    funext z
    have := occurs z
    simp only [pool,seen,A]
    grind
  have c := counts M I X l apart good
  rw [greedy_rank] at c
  have d := total M I X l
  rw [eq,indep] at d
  have h := Nat.add_left_cancel (c.trans d.symm)
  exact equalBits _ _ l subset h x t pos
    ⟨mem,restrict_take (fun _ _ => trivial) (.inr mem) wins⟩

/-- Compare rank fractions by clearing denominators. -/
theorem decrease (n r x i s : Nat) (cap : s+i ≤ r) :
    s*n + i*n ≤ r*x + r*(n-x) := by
  have := Nat.mul_le_mul_right n cap
  rw [Nat.add_mul] at this
  rw [← Nat.mul_add]
  exact Nat.le_trans this (Nat.mul_le_mul_left _ (by omega))

end
end LinearMatroid.ThinRestriction
