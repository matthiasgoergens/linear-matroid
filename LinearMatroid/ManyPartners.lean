import LinearMatroid.LocalOrder

/-! Project the second scan before revealing A. After contracting
the two sorts of mistakes, every remaining pick needs a later
support element in A. Lists run expensive first. -/
namespace LinearMatroid.ManyPartners
open Classical LocalOrder
noncomputable section
variable {α : Type}

theorem outside (M : Rank α) (D T : Mask α) (x : α) (t : List α)
    (h : pick M D T x t) : ¬D x ∧ takeItem M T x t := by
  refine ⟨?_, h.1, Rank.smaller (fun y hy => Or.inr hy) h.2⟩
  intro d
  have e : add x (pool D T t) = pool D T t := by
    funext y
    simp only [add,pool]
    grind
  have v := h.2
  rw [e] at v
  exact Nat.lt_irrefl _ v

/-- C contains sampled labels outside the rectangle. D additionally
contains the mistaken P winners in B and mistaken Q winners in A.
The support of each surviving y is its fundamental support at P. -/
theorem projected (M : Rank α) (A B C D T : Mask α)
    (bt : Sub B T) (cd : Sub C D)
    (x : α) (t : List α)
    (keep : takeItem M T x t → ¬ D x → B x)
    (support : Mask α) (ins : Sub support T)
    (loc : ∀ u, support u → ¬ D u → A u)
    (span : B x → ¬ D x → M.r (add x support) ≤ M.r support)
    (h : pick M D T x t) :
    pick M C B x t ∧ ∃ u, support u ∧ A u ∧ ¬ D u ∧ u ∉ t := by
  obtain ⟨out,win⟩ := outside M D T x t h
  have b := keep win out
  constructor
  · refine ⟨b,Rank.smaller ?_ h.2⟩
    intro u hu
    rcases hu with z | ⟨m,z⟩
    · exact Or.inl (cd u z)
    · exact Or.inr ⟨m,bt u z⟩
  · apply Classical.byContradiction
    intro no
    apply Nat.not_lt_of_ge (span b out)
    refine Rank.smaller ?_ h.2
    intro u hu
    by_cases d : D u
    · exact Or.inl d
    exact Or.inr ⟨Classical.byContradiction (fun n => no ⟨u,hu,loc u hu d,d,n⟩),ins u hu⟩

theorem needed (M : Rank α) (A B C D T : Mask α)
    (bt : Sub B T) (cd : Sub C D) (part : ∀ x, T x → ¬ D x → A x ∨ B x)
    (x : α) (t : List α)
    (noA : A x → takeItem M T x t → D x)
    (support : Mask α) (ins : Sub support T)
    (loc : ∀ u, support u → ¬ D u → A u)
    (span : B x → ¬ D x → M.r (add x support) ≤ M.r support)
    (h : pick M D T x t) :
    pick M C B x t ∧ ∃ u, support u ∧ A u ∧ ¬ D u ∧ u ∉ t := by
  apply projected M A B C D T bt cd x t _ support ins loc span h
  exact fun win out => (part x win.1 out).resolve_left (fun a => out (noA a win))

/-- At most one previously selected witness is lost per extra
contraction, even though we also introduce the sampled A labels. -/
theorem lost (M : Rank α) (B C D T : Mask α)
    (bt : Sub B T) (ct : Sub C T) (cd : Sub C D) (dt : Sub D T)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (sub : ∀ x t, (∃ l, xs = l ++ x::t) → pick M D T x t → pick M C B x t) :
    tally (fun x t => pick M C B x t ∧ ¬ pick M D T x t) xs ≤
      sizeOfMask (fun x => D x ∧ ¬ C x) xs := by
  have balance (ys : List α) (suffix : ∃ l, xs = l ++ ys) :
      tally (fun x t => pick M C B x t ∧ ¬ pick M D T x t) ys +
      tally (pick M D T) ys = tally (pick M C B) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      obtain ⟨l,e⟩ := suffix
      have := ih ⟨l++[x],by simp [e]⟩
      have := sub x t ⟨l,e⟩
      simp only [tally]
      grind
  have price (ys : List α) :
      tally (pick M C D) ys ≤ sizeOfMask (fun x => D x ∧ ¬ C x) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have aux (p : pick M C D x t) := And.intro p.1 (outside M C D x t p).1
      simp only [sizeOfMask,tally] at *
      grind
  have eq (U V : Mask α) (uv : Sub U V) : pool U V xs = V := by
    funext x
    simp [pool,seen,full]
    exact fun h => uv x h
  have a := total M C D xs
  have b := total M D T xs
  have c := total M C B xs
  have z := total M (pool C B xs) T xs
  rw [eq C D cd] at a
  rw [eq D T dt] at b
  rw [eq _ T (fun x h => h.elim (ct x) (fun u => bt x u.2))] at z
  have := price xs
  have := balance xs ⟨[],rfl⟩
  omega

end
end LinearMatroid.ManyPartners
