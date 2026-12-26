import LinearMatroid.IdealTickets

/-! A direct integral sandwich argument on comparison ideals. -/
namespace LinearMatroid.IdealSandwich
open Classical SwapComponents IdealTickets
variable {α : Type}

def Super (p : α → α → Prop) (g : Mask α → Int) :=
  ∀ S T, ideal p S → ideal p T → g S + g T ≤ g (cup S T) + g (cap S T)

private theorem force (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p : α → α → Prop) (g : Mask α → Int) (sg : Super p g)
    (x : α) (t : List α)
    (fit : ∀ S, ideal p S → g S ≤ M.r (seen S (x::t)))
    (S : Mask α) (s : ideal p S) (bad : (M.r (seen S t) : Int) < g S) :
    ∀ T, ideal p T → ¬ T x → g T + 1 ≤ M.r (add x (seen T t)) := by
  intro T h no
  have a := sg S T s h
  have b := fit (cup S T) (idealsCup s h)
  have c := fit (cap S T) (idealsCap s h)
  have z := Posterior.rankSubmod M xs full (seen S t) (add x (seen T t))
  have j : Sub (seen (cup S T) (x::t)) (Freeze.join (seen S t) (add x (seen T t))) := by
    intro y
    simp only [seen,cup,Freeze.join,add,List.mem_cons]
    grind
  have k : Sub (seen (cap S T) (x::t)) (fun y => seen S t y ∧ add x (seen T t) y) := by
    intro y
    simp only [seen,cap,add,List.mem_cons]
    grind
  have := HiddenHierarchy.mono M xs full j
  have := HiddenHierarchy.mono M xs full k
  omega

theorem select (xs : List α) (full : ∀ x, x ∈ xs) (p : α → α → Prop)
    (t : List α) (M : Rank α)
    (g : Mask α → Int) (sg : Super p g)
    (fit : ∀ S, ideal p S → g S ≤ M.r (seen S t)) :
    ∃ B : List α, M.r (labels B) = B.length ∧
      ∀ S, ideal p S → g S ≤ sizeOfMask S B := by
  induction t generalizing M g with
  | nil =>
    refine ⟨[],?_,?_⟩
    · rw [show labels ([] : List α) = fun _ => False by funext z; simp [labels],M.zero]
      rfl
    · intro S h
      have a := fit S h
      rw [show seen S [] = fun _ => False by funext z; simp [seen],M.zero] at a
      exact a
  | cons x t ih =>
    by_cases ok : ∀ S, ideal p S → g S ≤ M.r (seen S t)
    · exact ih M g sg ok
    obtain ⟨S,b⟩ := Classical.not_forall.mp ok
    obtain ⟨s,bad⟩ := Classical.not_imp.mp b
    have must := force M xs full p g sg x t fit S s (by omega)
    have up : M.r (seen S t) < M.r (add x (seen S t)) := by
      have := fit S s
      have u : Sub (seen S (x::t)) (add x (seen S t)) := by
        intro z
        simp only [seen,add,List.mem_cons]
        grind
      have := HiddenHierarchy.mono M xs full u
      omega
    have one : M.r (add x (fun _ => False)) = 1 := by
      have := Rank.smaller (A := fun _ => False) (fun _ e => e.elim) up
      have := M.zero
      have := M.step x (fun _ => False)
      omega
    let f := fun U : Mask α => g U - if U x then 1 else 0
    have sf : Super p f := by
      intro U V u v
      have := sg U V u v
      simp only [f,cup,cap] at *
      grind
    have hf (U : Mask α) (u : ideal p U) :
        f U ≤ (after M xs full x).r (seen U t) := by
      simp only [f,after,one]
      by_cases ux : U x
      · have := fit U u
        rw [show seen U (x::t) = add x (seen U t) by
          funext y; simp only [seen,add,List.mem_cons]; grind] at this
        simp only [ux,↓reduceIte]
        omega
      have := must U u ux
      simp only [ux,↓reduceIte]
      omega
    obtain ⟨B,i,w⟩ := ih (after M xs full x) f sf hf
    refine ⟨x::B,?_,fun U u => ?_⟩
    · simp only [after,one] at i
      have lo := HiddenHierarchy.mono M xs full (A := add x (fun _ => False))
        (B := add x (labels B)) (fun _ z => z.imp_right (fun e => e.elim))
      rw [show labels (x::B) = add x (labels B) by funext z; simp [labels,add],
          List.length_cons]
      omega
    have := w U u
    simp only [f,sizeOfMask,tally] at this ⊢
    split <;> split at this <;> first | omega | contradiction

theorem basis (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p : α → α → Prop) (g : Mask α → Int) (sg : Super p g)
    (fit : ∀ S, ideal p S → g S ≤ M.r S) :
    ∃ B : List α, M.r (labels B) = B.length ∧ B.length = M.r allItems ∧
      ∀ S, ideal p S → g S ≤ sizeOfMask S B := by
  have h (S : Mask α) (s : ideal p S) : g S ≤ M.r (seen S xs) := by
    rw [show seen S xs = S by funext x; simp [seen,full]]
    exact fit S s
  obtain ⟨A,i,w⟩ := select xs full p xs M g sg h
  obtain ⟨B,u,v,k⟩ := extendBasis M xs full A i
  exact ⟨B,u,v,fun S s => by have := k S; have := w S s; omega⟩

end LinearMatroid.IdealSandwich

namespace LinearMatroid.IdealSandwich
open SwapComponents IdealTickets
variable {α : Type}

/-- A signed predictor may use negative weights, offsets, and joint bonuses.
Only the width of the two-sided error interval is charged. -/
theorem oscillation (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p : α → α → Prop) (g : Mask α → Int) (sg : Super p g)
    (lo hi : Int) (fit : ∀ S, ideal p S →
      lo ≤ g S - M.r S ∧ g S - M.r S ≤ hi) :
    ∃ B : List α, M.r (labels B) = B.length ∧ B.length = M.r allItems ∧
      ∀ S, ideal p S → (M.r S : Int) - sizeOfMask S B ≤ hi - lo := by
  let f := fun S => g S - hi
  have sf : Super p f := by
    intro A B a b
    have := sg A B a b
    unfold f
    omega
  obtain ⟨B,i,e,w⟩ := basis M xs full p f sf (fun S h => by
    have := fit S h
    unfold f
    omega)
  refine ⟨B,i,e,fun S h => ?_⟩
  have := (fit S h).1
  have k := w S h
  unfold f at k
  omega
end LinearMatroid.IdealSandwich
