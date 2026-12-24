import Std

/-! Any square binary matrix can be made nonsingular by choosing
only its diagonal. Columns and rows use the same index list. -/
namespace LinearMatroid.BinaryDiagonal
open Classical
noncomputable section
variable {α : Type}
abbrev Row (α : Type) := α → Bool
abbrev Matrix (α : Type) := α → Row α

def dot (r v : Row α) : List α → Bool
  | [] => false
  | x::xs => (r x && v x) ^^ dot r v xs

def kernelFree (A : Matrix α) (xs : List α) :=
  ∀ v, (∀ i ∈ xs, dot (A i) v xs = false) → ∀ j ∈ xs, v j = false

theorem linear (r u v : Row α) (xs : List α) :
    dot r (fun x => u x ^^ v x) xs = (dot r u xs ^^ dot r v xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dot,ih]
    cases r x <;> cases u x <;> cases v x <;>
      cases dot r u xs <;> cases dot r v xs <;> rfl

theorem agree (r s u v : Row α) (xs : List α)
    (hr : ∀ i ∈ xs, r i = s i) (hu : ∀ i ∈ xs, u i = v i) :
    dot r u xs = dot s v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dot,dot,hr x (by simp),hu x (by simp),
      ih (fun i m => hr i (by simp [m])) (fun i m => hu i (by simp [m]))]

theorem unique {A : Matrix α} {xs : List α} (h : kernelFree A xs) (u v : Row α)
    (e : ∀ i ∈ xs, dot (A i) u xs = dot (A i) v xs) :
    ∀ j ∈ xs, u j = v j := by
  have z := h (fun x => u x ^^ v x) (fun i m => by rw [linear,e i m]; simp)
  intro j m
  have b : (u j ^^ v j) = false := z j m
  cases a : u j <;> cases c : v j <;> simp_all

theorem chooseBit {A : Matrix α} {xs : List α} (h : kernelFree A xs) (x : α) :
    ∃ b : Bool, ∀ v : Row α, (∀ i ∈ xs, dot (A i) v xs = A i x) →
      dot (A x) v xs ≠ b := by
  by_cases c : ∃ v : Row α, ∀ i ∈ xs, dot (A i) v xs = A i x
  · obtain ⟨u,hu⟩ := c
    refine ⟨!(dot (A x) u xs),?_⟩
    intro v hv
    have e := unique h v u (fun i m => (hv i m).trans (hu i m).symm)
    rw [agree _ _ v u xs (fun _ _ => rfl) e]
    cases dot (A x) u xs <;> decide
  · exact ⟨false,fun v hv => False.elim (c ⟨v,hv⟩)⟩

theorem complete (A : Matrix α) (xs : List α) (nd : xs.Nodup) :
    ∃ B : Matrix α, kernelFree B xs ∧ ∀ i j, i ≠ j → B i j = A i j := by
  induction xs with
  | nil => exact ⟨A,by simp [kernelFree],fun _ _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨B,h,off⟩ := ih nd
    obtain ⟨b,avoid⟩ := chooseBit h x
    let D : Matrix α := fun i j => if i = x ∧ j = x then b else B i j
    refine ⟨D,?_,fun i j e => by
      have n : ¬ (i = x ∧ j = x) := fun a => e (a.1.trans a.2.symm)
      simp [D,n,off i j e]⟩
    intro v ker
    have old (i) (m : i ∈ xs) : dot (B i) v xs = (B i x && v x) := by
      have eq : D i = B i := by
        have n : i ≠ x := fun e => fresh (e ▸ m)
        funext j; simp [D,n]
      have z := ker i (by simp [m])
      rw [dot,eq] at z
      simp at z
      exact z.symm
    cases e : v x with
    | false =>
      have z := h v (fun i m => by simp [old i m,e])
      intro j m
      rcases List.mem_cons.mp m with rfl | a
      · exact e
      · exact z j a
    | true =>
      have n := avoid v (fun i m => by simp [old i m,e])
      have z := ker x (by simp)
      have eq : dot (D x) v xs = dot (B x) v xs := by
        apply agree _ _ _ _ _ _ (fun _ _ => rfl)
        intro i m
        have a : i ≠ x := fun e => fresh (e ▸ m)
        simp [D,a]
      rw [dot,eq,e,show D x x = b by simp [D]] at z
      cases b <;> cases a : dot (B x) v xs <;> simp_all

end
end LinearMatroid.BinaryDiagonal
