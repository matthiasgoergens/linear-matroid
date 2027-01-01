import LinearMatroid.SeparatedOrders

/-! Answer-only filters leave an unrestricted permutation in the middle.
Lists are expensive first. -/
namespace LinearMatroid.FilterOrders
open Classical LocalOrder SeparatedOrders
noncomputable section
variable {α : Type}

def reports (xs : List α) (test : α → List α → Prop) (B : Mask α) :=
  ∀ x t, (∃ a, xs = a ++ x::t) → (B x ↔ test x t)

private theorem fixedCount (xs : List α) (test : α → List α → Prop) (B : Mask α)
    (h : reports xs test B) : sizeOfMask B xs = tally test xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    specialize ih (fun y u ⟨a,e⟩ => h y u ⟨x::a,by simp [e]⟩)
    unfold sizeOfMask at *
    rw [tally,tally,ih,h x t ⟨[],rfl⟩]

private theorem sameSize {xs ys : List α} (perm : ys.Perm xs) (B : Mask α) :
    sizeOfMask B ys = sizeOfMask B xs := by
  induction perm with
  | nil => rfl
  | cons x _ ih => unfold sizeOfMask at *; rw [tally,tally,ih]
  | swap => simp only [sizeOfMask,tally]; omega
  | trans _ _ l r => exact l.trans r

private theorem uniqueTail {ys a b s t : List α} {x : α}
    (nd : ys.Nodup) (l : ys = a ++ x::s) (r : ys = b ++ x::t) : s = t := by
  have eq := List.append_eq_append_iff.mp (l.symm.trans r)
  rcases eq with ⟨_|⟨y,u⟩,_,h⟩|⟨_|⟨y,u⟩,_,h⟩
  · simpa using h
  · rw [l] at nd
    have := (List.nodup_append.mp nd).2.1
    simp [h] at this; grind
  · simpa using h.symm
  · rw [r] at nd
    have := (List.nodup_append.mp nd).2.1
    simp [h] at this; grind

def part (A : Mask α) (xs : List α) := xs.filter fun x => decide (A x)

theorem blocks (xs mid : List α) (W Z : Mask α) (dis : ∀ x, W x → ¬Z x)
    (perm : mid.Perm (part (fun x => ¬W x ∧ ¬Z x) xs)) :
    (part Z xs ++ mid ++ part W xs).Perm xs := by
  have a := List.filter_append_perm (fun x => decide (W x)) xs
  let rest := xs.filter fun x => !decide (W x)
  have b := List.filter_append_perm (fun x => decide (Z x)) rest
  have eq : part Z rest = part Z xs := by
    unfold part rest
    rw [List.filter_filter]
    congr 1
    funext x
    have := dis x
    by_cases h : W x <;> simp_all
  have aux : part (fun x => ¬W x ∧ ¬Z x) xs = rest.filter (fun x => !decide (Z x)) := by
    unfold part rest
    rw [List.filter_filter]
    congr 1
    funext x
    simp [Bool.and_comm]
  rw [← eq]
  rw [aux] at perm
  exact (((perm.append_left (part Z rest)).trans b).append_right (part W xs)).trans
    (List.perm_append_comm.trans a)

theorem keep (M : Rank α) (xs mid : List α) (W Z : Mask α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (dis : ∀ x, W x → ¬Z x)
    (perm : mid.Perm (part (fun x => ¬W x ∧ ¬Z x) xs)) :
    let ys := part Z xs ++ mid ++ part W xs
    (∀ A B, reports xs (inBit M A) B → Sub B W → reports ys (inBit M A) B) ∧
    (∀ A B, reports xs (takeItem M A) B → (∀ x, A x → ¬B x → Z x) →
      reports ys (takeItem M A) B) := by
  intro ys
  have py : ys.Perm xs := blocks xs mid W Z dis perm
  have fy (x : α) := (py.mem_iff (a := x)).mpr (full x)
  have ny := py.nodup_iff.mpr nd
  constructor
  · intro A B h sub
    have eq := (sameSize py B).trans (fixedCount xs _ B h)
    have le : tally (inBit M A) ys ≤ sizeOfMask B ys := by
      have := (count M A xs full).2
      have := (count M A ys fy).2
      omega
    apply exact_at (P := fun x _ => B x) _ le
    rintro x t ⟨a,e⟩ bx
    obtain ⟨b,u,hu⟩ := List.mem_iff_append.mp (full x)
    have w := (h x u ⟨b,hu⟩).mp bx
    have r : ys = (part Z xs ++ mid ++ part W b) ++ x :: part W u := by
      unfold ys
      conv => lhs; rhs; rw [hu]
      simp [part,List.filter_append,sub x bx]
    have := uniqueTail ny e r
    subst t
    refine ⟨w.1,Rank.smaller ?_ w.2⟩
    exact fun _ v => v.imp_right (fun z => ⟨(List.mem_filter.mp z.1).1,z.2⟩)
  · intro A B h sub
    have eq := (sameSize py B).trans (fixedCount xs _ B h)
    have le : sizeOfMask B ys ≤ tally (takeItem M A) ys := by
      rw [eq,greedy_rank,greedy_rank,show seen A xs = seen A ys by
        funext x; simp [seen,full,fy]]; exact Nat.le_refl _
    suffices sub' : ∀ x t, (∃ a, ys = a ++ x::t) → takeItem M A x t → B x from
      fun x t e => (exact_at (Q := fun x _ => B x) sub' le x t e).symm
    rintro x t ⟨a,e⟩ w
    apply Classical.byContradiction
    intro nb
    have z := sub x w.1 nb
    obtain ⟨b,u,hu⟩ := List.mem_iff_append.mp (full x)
    have r : ys = part Z b ++ x :: (part Z u ++ mid ++ part W xs) := by
      unfold ys
      conv => lhs; lhs; lhs; rw [hu]
      simp [part,List.filter_append,z]
    have := uniqueTail ny e r
    subst t
    apply nb
    apply (h x u ⟨b,hu⟩).mpr
    refine ⟨w.1,Rank.smaller ?_ w.2⟩
    intro y hy
    refine ⟨?_,hy.2⟩
    have m := perm.mem_iff (a := y)
    simp only [part,List.mem_filter,decide_eq_true_eq] at m
    simp only [part,List.mem_append,List.mem_filter,decide_eq_true_eq]
    have := full y
    by_cases zz : Z y
    · exact Or.inl (.inl ⟨hy.1,zz⟩)
    by_cases wy : W y
    · exact Or.inr ⟨this,wy⟩
    exact Or.inl (.inr (m.mpr ⟨this,wy,zz⟩))

end
end LinearMatroid.FilterOrders
