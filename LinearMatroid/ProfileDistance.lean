import LinearMatroid.ProfileThinning

/-! Optional row copies interleaved with a fixed scan. Counting
rejected row copies is monotone and one-Lipschitz under insertion. -/
namespace LinearMatroid.ProfileDistance
open Classical Freeze
noncomputable section
variable {α : Type}

def rejects (M : Rank α) (fixed rows : Mask α) :=
  fun x t => ¬ fixed x ∧ rows x ∧ ¬ takeItem M (join fixed rows) x t

def background (M : Rank α) (fixed rows : Mask α) :=
  fun x t => fixed x ∧ takeItem M (join fixed rows) x t

def count (fixed rows : Mask α) :=
  fun (x : α) (_ : List α) => ¬ fixed x ∧ rows x

theorem compare (P Q : α → List α → Prop) (xs : List α)
    (h : ∀ x t, P x t → Q x t) : tally P xs ≤ tally Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := h x t
    simp only [tally]
    split <;> split <;> grind

theorem balance (M : Rank α) (F A : Mask α) (xs : List α) :
    tally (rejects M F A) xs + M.r (seen (join F A) xs) =
      tally (count F A) xs + tally (background M F A) xs := by
  rw [← greedy_rank]
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have := show takeItem M (join F A) x t → F x ∨ A x from fun h => h.1
    simp only [tally, rejects, background, count] at *
    grind

theorem insertion (M : Rank α) (F A B : Mask α) (xs : List α)
    (sub : Sub A B) (span : M.r (seen (join F A) xs) ≤ M.r (seen (join F B) xs)) :
    tally (rejects M F A) xs ≤ tally (rejects M F B) xs ∧
    tally (rejects M F B) xs + tally (count F A) xs ≤
      tally (rejects M F A) xs + tally (count F B) xs := by
  have inc : Sub (join F A) (join F B) := fun x h => h.imp_right (sub x)
  constructor
  · apply compare
    intro x t a
    exact ⟨a.1, sub x a.2.1, fun b => a.2.2 (restrict_take inc (.inr a.2.1) b)⟩
  · have h : tally (background M F B) xs ≤ tally (background M F A) xs :=
      compare _ _ _ (fun _ _ a => ⟨a.1, restrict_take inc (.inl a.1) a.2⟩)
    have := balance M F A xs
    have := balance M F B xs
    omega

/-- Neither row set needs to contain the other. -/
theorem distance (M : Rank α) (F A B : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    tally (rejects M F A) xs ≤ tally (rejects M F B) xs +
      tally (fun x _ => ¬ F x ∧ A x ∧ ¬ B x) xs := by
  have mono (P Q : Mask α) (s : Sub P Q) :
      M.r (seen P xs) ≤ M.r (seen Q xs) := by
    have h := LocalOrder.total M P Q xs
    rw [show LocalOrder.pool P Q xs = Q by
      funext x; simp [LocalOrder.pool,seen,full]; exact s x] at h
    rw [show seen P xs = P by funext x; simp [seen,full],
        show seen Q xs = Q by funext x; simp [seen,full]]
    omega
  let C : Mask α := fun x => A x ∧ B x
  have l := (insertion M F C A xs (fun _ a => a.1)
    (mono _ _ (fun _ h => h.imp_right And.left))).2
  have r := (insertion M F C B xs (fun _ a => a.2)
    (mono _ _ (fun _ h => h.imp_right And.right))).1
  have splitCount (ys : List α) : tally (count F A) ys = tally (count F C) ys +
      tally (fun x _ => ¬ F x ∧ A x ∧ ¬ B x) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [tally,count,C] at *
      grind
  have := splitCount xs
  omega

end
end LinearMatroid.ProfileDistance
