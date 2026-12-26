import LinearMatroid.HiddenHierarchy
import LinearMatroid.SwapComponents
import LinearMatroid.Posterior
import LinearMatroid.InversionMatch

/-! Turn signed modular errors on the ideals of a comparison transcript
into a single ordinary matroid nullity, without knowing the true order. -/
namespace LinearMatroid.IdealGap
open Classical LocalOrder SwapComponents InversionMatch
noncomputable section
variable {α : Type}

def hits (xs : List α) (H S : Mask α) := sizeOfMask (fun y => H y ∧ S y) xs

theorem splitCount (xs : List α) (H S : Mask α) :
    sizeOfMask H xs = hits xs H S +
      sizeOfMask (fun y => H y ∧ allItems y ∧ ¬ S y) xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    simp only [hits, sizeOfMask, tally, allItems] at *
    grind

theorem lip (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A J : Mask α) :
    M.r A ≤ M.r J + sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ J y) xs := by
  have b (ys : List α) : tally (LocalOrder.pick M J A) ys ≤
      sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ J y) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have a (e : LocalOrder.pick M J A x t) : A x ∧ allItems x ∧ ¬ J x := by
        refine ⟨e.1,trivial,fun j => ?_⟩
        have c : add x (pool J A t) = pool J A t := by
          funext y
          exact propext ⟨fun z => z.elim (fun h => Or.inl (h.symm ▸ j)) id,Or.inr⟩
        have := e.2
        rw [c] at this
        omega
      simp only [sizeOfMask,tally] at *
      grind
  have inc : Sub A (pool J A xs) := fun y h => Or.inr ⟨full y,h⟩
  have := HiddenHierarchy.mono M xs full inc
  have := total M J A xs
  have := b xs
  omega

/-- The same completion works for every ticket mask H. -/
theorem complete (M : Rank α) (p : α → α → Prop) (xs : List α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) :
    ∃ N : Rank α,
      (∀ S, ideal p S → N.r S = M.r S) ∧
      (∀ H d, sizeOfMask H xs ≤ N.r H + d ↔
        ∀ S, ideal p S → hits xs H S ≤ M.r S + d) ∧
      (∀ H, M.r H ≤ N.r H) := by
  obtain ⟨N,agree,_,upper,attain⟩ := IdealExtension.extend (ideal p) M.r xs allItems nd
    (by unfold ideal; simp) (fun _ _ a b => idealsCup a b)
    (fun _ _ a b => idealsCap a b) M.zero
    (fun A J _ _ => Posterior.rankSubmod M xs full A J)
    (fun A J _ _ => lip M xs full A J)
  refine ⟨N,agree,?_,?_⟩
  · intro H d
    constructor
    · intro bound S h
      have := upper H S h
      have := splitCount xs H S
      omega
    · intro fit
      obtain ⟨S,h,e⟩ := attain H
      have := fit S h
      have := splitCount xs H S
      omega
  · intro H
    obtain ⟨S,_,e⟩ := attain H
    rw [e]
    exact lip M xs full H S

theorem sameWinners {M N : Rank α} {p : α → α → Prop}
    (agree : ∀ S, ideal p S → N.r S = M.r S)
    (q : Order α) (extendsP : ∀ a b, p a b → q.pos a < q.pos b) :
    win N q = win M q := by
  funext x
  have h : ideal p (fun z => q.pos z < q.pos x) :=
    fun a b e t => Nat.lt_trans (extendsP a b e) t
  have k : ideal p (add x (fun z => q.pos z < q.pos x)) := by
    intro a b e t
    exact Or.inr (t.elim (fun u => u ▸ extendsP a b e) (h a b e))
  unfold win
  simp only [agree _ h,agree _ k]

theorem repair (M : Rank α) (p : α → α → Prop) (xs : List α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (H : Mask α) (a b : Nat)
    (fit : ∀ S, ideal p S →
      hits xs H S ≤ M.r S + a ∧ M.r S ≤ hits xs H S + b) :
    ∃ N : Rank α, (∀ q : Order α, (∀ x y, p x y → q.pos x < q.pos y) →
      win N q = win M q) ∧ sizeOfMask H xs ≤ N.r H + a ∧
      ∀ B : Mask α, (∀ S, hits xs H S ≤ hits xs B S + a) →
        ∀ S, ideal p S → N.r S ≤ hits xs B S + (a+b) := by
  obtain ⟨N,agree,test,_⟩ := complete M p xs nd full
  refine ⟨N,sameWinners agree,(test H a).mpr (fun S h => (fit S h).1),?_⟩
  intro B near S h
  rw [agree S h]
  have := near S
  have := (fit S h).2
  omega
end
end LinearMatroid.IdealGap
