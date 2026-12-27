import LinearMatroid.DotCells

/-! Extending local comparisons of scores to every exchange at greedy. -/
namespace LinearMatroid.ParallelScores
open InversionMatch DotCells Freeze HiddenHierarchy
variable {α : Type}

def before (p : Order α) (x : α) : Mask α := fun i => p.pos i < p.pos x

def square (M : Rank α) (S : Mask α) (b x : α) :=
  b ≠ x ∧ M.r (add b S) = M.r S + 1 ∧ M.r (add x S) = M.r S + 1 ∧
    M.r (add x (add b S)) = M.r S + 1

def falling (f : α → Mask α → Nat) :=
  ∀ x A B, Sub A B → f x B ≤ f x A

/-- Each exchange has a parallel witness between the two actual prefixes.
Earlier rejected labels must be included only up to b, not up to x. -/
theorem between (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p : Order α) (b x : α) (e : fund M p x b) (lose : ¬ win M p x) :
    ∃ S, Sub (before p b) S ∧ Sub (add b S) (before p x) ∧ square M S b x := by
  let A := before p b
  let W : Mask α := fun i => win M p i ∧ i ≠ b
  let S := join A (fun i => fund M p x i ∧ i ≠ b)
  let C := canonical xs full M p
  have early (i : α) (h : fund M p x i) : p.pos i < p.pos x := by
    have l := C.early x i h
    have ne : p.pos i ≠ p.pos x := fun eq => lose ((p.inj eq) ▸ h.1)
    omega
  have bx := early b e
  have sp : Sub (add b S) (before p x) := by
    intro i h
    rcases h with rfl | a | g
    · exact bx
    · exact Nat.lt_trans a bx
    · exact early i g.1
  have flat : M.r (join W A) = M.r W := by
    let D := pre p (p.pos b) (win M p)
    have dw : Sub D W := fun i h => ⟨h.1,fun eq => by have := h.2; subst i; omega⟩
    have u := dr M xs full dw A
    rw [show join D A = A by
          funext i; exact propext ⟨fun h => h.elim (fun v => v.2) id,Or.inr⟩] at u
    have t : M.r D = M.r A := prefRank M p _
    have := mono M xs full (A := W) (B := join W A) (fun i h => Or.inl h)
    omega
  have mx : M.r S < M.r (add x S) := by
    have u := mono M xs full (A := add x W) (B := add x (join W A))
      (fun i h => h.imp_right Or.inl)
    have v : M.r W < M.r (add x W) := e.2
    apply Rank.smaller (B := join W A)
    · intro i h
      exact h.elim Or.inr (fun z => Or.inl ⟨z.1.1,z.2⟩)
    omega
  have span : M.r (add x (add b S)) ≤ M.r (add b S) := by
    have sub : Sub (fund M p x) (add b S) := by
      intro i h
      by_cases z : i = b
      · exact Or.inl z
      exact Or.inr (Or.inr ⟨h,z⟩)
    have a : M.r (add x (fund M p x)) ≤ M.r (fund M p x) := C.span x
    have := M.diminish x _ _ sub
    omega
  have := mono M xs full (A := add x S) (B := add x (add b S))
    (fun i h => h.imp_right Or.inr)
  have := M.step b S
  refine ⟨S,fun _ h => Or.inl h,sp,fun h => lose (h ▸ e.1),by omega,by omega,by omega⟩

theorem localToGlobal (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p : Order α) (f : α → Mask α → Nat) (anti : falling f)
    (b x : α) (e : fund M p x b) (lose : ¬ win M p x)
    (ok : ∀ S, square M S b x → f x (add b S) ≤ f b S) :
    f x (before p x) ≤ f b (before p b) := by
  obtain ⟨S,a,c,h⟩ := between M xs full p b x e lose
  exact Nat.le_trans (anti x _ _ c) (Nat.le_trans (ok S h) (anti b _ _ a))

/-- Order score classes from high to low, preserving the actual order
within ties. The output bits agree everywhere. -/
theorem stable (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p q : Order α) (f : α → Mask α → Nat) (anti : falling f)
    (ok : ∀ S b x, square M S b x → f x (add b S) ≤ f b S)
    (sorted : ∀ b x, p.pos b < p.pos x →
      f x (before p x) ≤ f b (before p b) → q.pos b < q.pos x) :
    win M p = win M q := by
  have sub : Sub (win M q) (win M p) := by
    intro x w
    apply Classical.byContradiction
    intro lose
    let C := canonical xs full M p
    have inc : Sub (fund M p x) (before q x) := by
      intro b e
      have l := C.early x b e
      have ne : p.pos b ≠ p.pos x := fun eq => lose ((p.inj eq) ▸ e.1)
      exact sorted b x (by omega)
        (localToGlobal M xs full p f anti b x e lose (fun S => ok S b x))
    exact Nat.not_lt_of_ge (C.span x) (Rank.smaller inc w)
  funext b
  refine propext ⟨?_,sub b⟩
  intro w
  apply Classical.byContradiction
  intro no
  obtain ⟨x,h,_⟩ := matching w no
  exact h.2.1.2 (sub x h.2.1.1)

/-- Complete one Boolean threshold of a proposed score. -/
def close (M : Rank α) (g : α → Mask α → Prop) (b : α) (A : Mask α) :=
  g b A ∨ ∃ S x, Sub A S ∧ square M S b x ∧ g x (add b S)

def down (g : α → Mask α → Prop) :=
  ∀ b A S, Sub A S → g b S → g b A

def good (M : Rank α) (g : α → Mask α → Prop) :=
  ∀ S b x, square M S b x → g x (add b S) → g b S

theorem least (M : Rank α) (g : α → Mask α → Prop) (anti : down g) :
    down (close M g) ∧ good M (close M g) ∧
    (∀ b A, g b A → close M g b A) ∧
    ∀ h, down h → good M h → (∀ b A, g b A → h b A) →
      ∀ b A, close M g b A → h b A := by
  refine ⟨?_,?_,fun _ _ => Or.inl,?_⟩
  · intro b A S sub h
    rcases h with u | ⟨T,x,t,e,v⟩
    · exact Or.inl (anti b A S sub u)
    exact Or.inr ⟨T,x,fun i a => t i (sub i a),e,v⟩
  · intro S b x e h
    rcases h with u | ⟨T,y,t,d,_⟩
    · exact Or.inr ⟨S,x,fun _ a => a,e,u⟩
    have := Rank.smaller (M := M) (x := x) t (by rw [d.2.1]; omega)
    have := e.2.1
    have := e.2.2.2
    omega
  · intro h a k incl b A u
    rcases u with v | ⟨S,x,s,e,v⟩
    · exact incl b A v
    exact a b A S s (k S b x e (incl x _ v))

end LinearMatroid.ParallelScores
