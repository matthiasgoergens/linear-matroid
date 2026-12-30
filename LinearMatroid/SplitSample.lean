import LinearMatroid.Freeze

/-! Two equivalent ways to count the deficit of a proposed first side X
after contracting C inside X and deleting the complement of U outside X. -/
namespace LinearMatroid.SplitSample
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def left (M : Rank α) (C X U : Mask α) (x : α) (t : List α) :=
  pick M C X x t ∧ ¬ pick M C U x t

def right (M : Rank α) (C X U : Mask α) (x : α) (t : List α) :=
  pick M C U x t ∧ ¬ X x ∧ ¬ pick M X U x t

theorem balance (M : Rank α) (C X U : Mask α) (cx : Sub C X) (xu : Sub X U)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (left M C X U) xs = tally (right M C X U) xs := by
  have sum (ys : List α) :
      tally (left M C X U) ys + tally (pick M C U) ys =
      tally (right M C X U) ys + tally (pick M C X) ys + tally (pick M X U) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have a : pick M C U x t → X x → pick M C X x t := fun h hx =>
        ⟨hx,Rank.smaller (fun y p => Or.imp_right (fun z => ⟨z.1,xu y z.2⟩) p) h.2⟩
      have b : pick M X U x t → pick M C U x t := fun h =>
        ⟨h.1,Rank.smaller (fun y p => Or.imp_left (cx y) p) h.2⟩
      have d : pick M X U x t → ¬ X x := by
        intro h hx
        have e : add x (pool X U t) = pool X U t := by
          funext y; simp only [add,pool]; grind
        have := h.2
        rw [e] at this
        omega
      have f : pick M C X x t → X x := fun h => h.1
      simp only [tally,left,right] at *
      grind
  have eq (A B : Mask α) (ab : Sub A B) : pool A B xs = B := by
    funext x; simp [pool,seen,full]; exact ab x
  have a := total M C X xs
  have b := total M X U xs
  have c := total M C U xs
  rw [eq _ _ cx] at a
  rw [eq _ _ xu] at b
  rw [eq _ _ (fun x h => xu x (cx x h))] at c
  have := sum xs
  omega

theorem restrictLeft (M : Rank α) (C X U V : Mask α) (xu : Sub X U) (sub : Sub U V)
    (x : α) (t : List α) (h : left M C X U x t) : left M C X V x t := by
  refine ⟨h.1,fun z => h.2 ⟨?_,Rank.smaller ?_ z.2⟩⟩
  · exact xu x h.1.1
  · exact fun y p => Or.imp_right (fun q => ⟨q.1,sub y q.2⟩) p

theorem contractRight (M : Rank α) (C D X U : Mask α) (sub : Sub C D)
    (x : α) (t : List α) (h : right M D X U x t) : right M C X U x t :=
  ⟨⟨h.1.1, Rank.smaller (fun y p => Or.imp_left (sub y) p) h.1.2⟩,h.2⟩

theorem retainRight (M : Rank α) (C X U V : Mask α) (sub : Sub U V)
    (x : α) (t : List α) (h : right M C X V x t)
    (sample : U x) (blocked : ¬pick M X U x t) : right M C X U x t :=
  ⟨⟨sample, Rank.smaller (fun y p => Or.imp_right
    (fun q => ⟨q.1, sub y q.2⟩) p) h.1.2⟩,h.2.1,blocked⟩

theorem retainLeft (M : Rank α) (C D X U : Mask α) (sub : Sub C D)
    (x : α) (t : List α) (h : left M C X U x t)
    (available : pick M D X x t) : left M D X U x t :=
  ⟨available, fun z => h.2 ⟨z.1, Rank.smaller (fun y p => Or.imp_left (sub y) p) z.2⟩⟩

private theorem tallyLe (P Q : α → List α → Prop)
    (sub : ∀ x t, P x t → Q x t) (xs : List α) : tally P xs ≤ tally Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have := sub x t
    simp only [tally] at *
    grind

theorem lowerBound (M : Rank α) (C D X U V : Mask α) (cd : Sub C D) (dx : Sub D X)
    (xu : Sub X U) (uv : Sub U V) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (left M D X U) xs ≤ tally (left M C X V) xs := by
  apply Nat.le_trans _ (tallyLe _ _ (restrictLeft M C X U V xu uv) xs)
  rw [balance M D X U dx xu xs full, balance M C X U (fun x h => dx x (cd x h)) xu xs full]
  exact tallyLe _ _ (contractRight M C D X U cd) xs

end
end LinearMatroid.SplitSample
