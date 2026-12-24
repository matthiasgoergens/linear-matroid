import LinearMatroid.BatchRepair

/-! Width of a family of contractions on a common restriction.
A chain is stored expensive first, so a witness separates its head
from all cheaper chain elements. -/
namespace LinearMatroid.ProjectionWidth
open Classical LocalOrder
noncomputable section
variable {α ι : Type}

def jump (M : Rank α) (C : ι → Mask α) (A : Mask α) (x : α) (t : List α) :=
  ∃ i, pick M (C i) A x t

def chain (M : Rank α) (C : ι → Mask α) : List α → Prop
  | [] => True
  | x :: t => jump M C (fun _ => True) x t ∧ chain M C t

/-- Delete every label outside the union. A witness to a jump
continues to work when the cheaper suffix shrinks. -/
theorem extract (M : Rank α) (C : ι → Mask α) (A : Mask α)
    (xs : List α) (nd : xs.Nodup) :
    ∃ ys : List α, ys.Nodup ∧ (∀ y ∈ ys, y ∈ xs ∧ A y) ∧
      chain M C ys ∧ ys.length = tally (jump M C A) xs := by
  induction xs with
  | nil => exact ⟨[], by simp [chain,tally]⟩
  | cons x t ih =>
    obtain ⟨fresh,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨ys,ny,sub,ch,len⟩ := ih nt
    by_cases h : jump M C A x t
    · obtain ⟨i,a,inc⟩ := h
      have witness : jump M C (fun _ => True) x ys := by
        refine ⟨i,trivial,Rank.smaller ?_ inc⟩
        intro y hy
        exact hy.imp_right (fun z => sub y z.1)
      refine ⟨x::ys, List.nodup_cons.mpr ⟨fun hx => fresh (sub x hx).1,ny⟩,
        ?_, ⟨witness,ch⟩, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨by simp,a⟩
        exact ⟨List.mem_cons_of_mem _ (sub y hy).1,(sub y hy).2⟩
      · have h : jump M C A x t := ⟨i,a,inc⟩
        simp [tally,h,len,Nat.add_comm]
    · exact ⟨ys,ny,fun y hy => ⟨List.mem_cons_of_mem _ (sub y hy).1,
        (sub y hy).2⟩,ch,by simp [tally,h,len]⟩

theorem realise (M : Rank α) (C : ι → Mask α) (xs : List α)
    (h : chain M C xs) :
    tally (jump M C (fun _ => True)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    rw [chain] at h
    simp [tally,h.1,ih h.2,Nat.add_comm]

/-- Abstract separating masks, e.g. supports of sparse linear forms. -/
def triangular (D : Mask α → Prop) : List α → Prop
  | [] => True
  | x :: t => (∃ d, D d ∧ d x ∧ ∀ y ∈ t, ¬ d y) ∧ triangular D t

theorem criterion (M : Rank α) (C : ι → Mask α) (D : Mask α → Prop)
    (sep : ∀ x t, jump M C (fun _ => True) x t ↔
      ∃ d, D d ∧ d x ∧ ∀ y ∈ t, ¬ d y) (xs : List α) :
    chain M C xs ↔ triangular D xs := by
  induction xs with
  | nil => rfl
  | cons x t ih => rw [chain, triangular, sep, ih]

end
end LinearMatroid.ProjectionWidth
