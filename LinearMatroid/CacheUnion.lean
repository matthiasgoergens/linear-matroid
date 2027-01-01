import LinearMatroid.Revalidate

/-! A block can hide a new union winner only if it contains an old winner. -/
namespace LinearMatroid.CacheUnion
open Revalidate

variable {α ι : Type}

/-- A colouring partitions the old prefix. -/
def Colours (J : Keys α) (parts : ι → Keys α) : Prop :=
  (∀ x, J x ↔ ∃ i, parts i x) ∧
  (∀ x i j, parts i x → parts j x → i = j)

def CanAdd (ind : ι → Keys α → Prop) (J : Keys α) (x : α) : Prop :=
  ¬ J x ∧ ∃ parts, Colours J parts ∧ (∀ i, ind i (parts i)) ∧
    ∃ i, ind i (fun y => parts i y ∨ y = x)

/-- J is a greedy basis of the cheaper representatives. A full
winner x can extend J. Every row accepting x has a block in which x
is spanned by cheaper representatives. Then one such representative
is in J. -/
theorem openBlock (ind : ι → Keys α → Prop) (span : ι → Keys α → Keys α)
    (trans : ∀ i {A B}, Sub A (span i B) → Sub (span i A) (span i B))
    (test : ∀ i A y, ind i A → (¬ span i A y ↔ ¬ A y ∧ ind i (fun z => A z ∨ z = y)))
    (J : Keys α) (x : α) (rep : ι → Keys α)
    (covered : ∀ i A, ind i A → ¬ A x → ind i (fun z => A z ∨ z = x) →
      span i (rep i) x)
    (maximal : ∀ i y, rep i y → ¬ CanAdd ind J y)
    (extend : CanAdd ind J x) :
    ∃ i y, rep i y ∧ J y := by
  obtain ⟨fresh, parts, colour, valid, i, accepts⟩ := extend
  have absent : ¬ parts i x := fun h => fresh ((colour.1 x).mpr ⟨i,h⟩)
  have free := (test i _ x (valid i)).mpr ⟨absent,accepts⟩
  apply Classical.byContradiction
  intro shut
  apply free
  apply trans i _ x (covered i _ (valid i) absent accepts)
  intro y hy
  apply Classical.byContradiction
  intro outside
  exact maximal i y hy ⟨fun j => shut ⟨i,y,hy,j⟩, parts, colour, valid,
    i, ((test i _ y (valid i)).mp outside).2⟩

/-- Uniform bound on opening or refreshing a list of winning keys. -/
theorem work (B D P : Nat) (sizes : List (List Nat)) (budget : B*D ≤ P)
    (degree : ∀ l ∈ sizes, l.length ≤ D)
    (blocks : ∀ l ∈ sizes, ∀ k ∈ l, k ≤ B) :
    (sizes.map List.sum).sum ≤ P*sizes.length := by
  have bound (l : List Nat) (small : ∀ k ∈ l, k ≤ B) : l.sum ≤ B*l.length := by
    induction l with
    | nil => simp
    | cons k ks ih =>
      have := small k (by simp)
      have := ih (fun y hy => small y (by simp [hy]))
      simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
      omega
  induction sizes with
  | nil => simp
  | cons l ls ih =>
    have tail := ih (fun a h => degree a (by simp [h])) (fun a h => blocks a (by simp [h]))
    have head := bound l (blocks l (by simp))
    have := Nat.mul_le_mul_left B (degree l (by simp))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
end LinearMatroid.CacheUnion
