import LinearMatroid.HiddenHierarchy
import LinearMatroid.EssentialIdeals

/-! Quantitative splitting by an auxiliary greedy answer. -/
namespace LinearMatroid.ParallelSplit
open Classical
noncomputable section
variable {α : Type} (M N : Rank α)

def conflict (b x : α) := ∃ S,
    M.r (add b S) = M.r S + 1 ∧ M.r (add x S) = M.r S + 1 ∧
    M.r (add x (add b S)) = M.r S + 1 ∧
    N.r (add b S) = N.r S ∧ N.r (add x S) = N.r S + 1


theorem enlarge (xs : List α) (full : ∀ x, x ∈ xs)
    (A B : Mask α) (ab : Sub A B) (eq : N.r A = N.r B)
    (x : α) (nx : N.r B < N.r (add x B))
    (safe : ∀ b, B b → ¬ A b → ¬ conflict M N b x)
    (mx : M.r A < M.r (add x A)) : M.r B < M.r (add x B) := by
  have go (t : List α) (inB : ∀ y ∈ t, B y) :
      let D : Mask α := fun y => A y ∨ y ∈ t
      M.r D < M.r (add x D) := by
    induction t with
    | nil => simpa using mx
    | cons b t ih =>
      let S : Mask α := fun y => A y ∨ y ∈ t
      have sb : Sub S B := fun y h => h.elim (ab y) (fun e => inB y (by simp [e]))
      have bs := inB b (by simp)
      have u : M.r S < M.r (add x S) := ih (fun y h => inB y (by simp [h]))
      have v := Rank.smaller sb nx
      have d : (fun y => A y ∨ y ∈ b::t) = add b S := by
        funext y; simp [add,S,or_left_comm]
      dsimp only
      rw [d]
      by_cases ba : A b
      · rw [show add b S = S by
              funext y
              exact propext ⟨fun h => h.elim (fun e => Or.inl (e.symm ▸ ba)) id,Or.inr⟩]
        exact u
      apply byContradiction
      intro fail
      have lo := HiddenHierarchy.mono N xs full (A := A) (B := S) (fun _ h => Or.inl h)
      have hi := HiddenHierarchy.mono N xs full (A := add b S) (B := B)
        (fun y h => h.elim (fun e => e.symm ▸ bs) (sb y))
      have := M.step b S
      have := M.step x S
      have := N.step x S
      have := N.step b S
      have := M.step x (add b S)
      have h := HiddenHierarchy.mono M xs full (A := add x S) (B := add x (add b S))
        (fun _ z => Or.imp id Or.inr z)
      exact safe b bs ba ⟨S,by omega,by omega,by omega,by omega,by omega⟩
  have e : (fun y => A y ∨ y ∈ xs.filter (fun z => decide (B z))) = B := by
    funext y; simp [full]; exact ab y
  have z := go (xs.filter (fun z => decide (B z))) (by simp)
  dsimp only at z
  rwa [e] at z

/-- Most expensive first. -/
def answer (Y : Mask α) : List α → Prop
  | [] => True
  | x::t => (Y x ↔ takeItem N allItems x t) ∧ answer Y t

theorem span (Y : Mask α) (t : List α) (h : answer N Y t) :
    N.r (seen Y t) = N.r (seen allItems t) := by
  have a : tally (takeItem N allItems) t ≤ tally (takeItem N Y) t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨e,b⟩ := h
      have imp (w : takeItem N allItems x t) : takeItem N Y x t :=
        restrict_take (fun _ _ => trivial) (e.mpr w) w
      have := ih b
      simp only [tally]; split <;> split <;> grind
  rw [greedy_rank,greedy_rank] at a
  have b : tally (takeItem N Y) t ≤ tally (takeItem N allItems) t := by
    clear a
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨e,b⟩ := h
      have imp (w : takeItem N Y x t) := e.mp w.1
      have := ih b
      simp only [tally]; split <;> split <;> grind
  rw [greedy_rank,greedy_rank] at b
  exact Nat.le_antisymm b a

/-- The cover may be chosen after seeing the answer Y. -/
theorem deficit (xs : List α) (full : ∀ x, x ∈ xs)
    (Y D : Mask α) (h : answer N Y xs)
    (cover : ∀ b x, ¬ Y b → Y x → conflict M N b x → D b ∨ D x) :
    M.r Y ≤ tally (fun x t => Y x ∧ takeItem M allItems x t) xs + sizeOfMask D xs := by
  let Z : Mask α := fun x => Y x ∨ D x
  have charge (t : List α) (ans : answer N Y t) :
      tally (takeItem M Z) t ≤
        tally (fun x u => Y x ∧ takeItem M allItems x u) t + sizeOfMask D t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨e,b⟩ := ans
      have imp (p : takeItem M Z x t) (d : ¬ D x) : Y x ∧ takeItem M allItems x t := by
        have y := Or.resolve_right p.1 d
        have ab : Sub (seen Z t) (seen allItems t) := fun _ a => ⟨a.1,trivial⟩
        have l := HiddenHierarchy.mono N xs full (A := seen Y t) (B := seen Z t)
          (fun _ a => ⟨a.1,Or.inl a.2⟩)
        have u := HiddenHierarchy.mono N xs full ab
        have := span N Y t b
        refine ⟨y,trivial,enlarge M N xs full _ _ ab (by omega) x (e.mp y).2 ?_ p.2⟩
        intro j jt out bad
        have no : ¬ Z j := fun z => out ⟨jt.1,z⟩
        exact no (Or.inr ((cover j x (fun z => no (Or.inl z)) y bad).resolve_right d))
      have := ih b
      simp only [sizeOfMask,tally] at this ⊢
      split <;> split <;> split <;> grind
  have a := charge xs h
  rw [greedy_rank,show seen Z xs = Z by funext x; simp [seen,full]] at a
  exact Nat.le_trans (HiddenHierarchy.mono M xs full (fun _ h => Or.inl h)) a

/-- A minimum of a lift and a shifted quotient never separates a
parallel pair by giving different individual increments. -/
theorem bracket (U L : Mask α → Nat)
    (eq : ∀ A, N.r A = min (U A) (L A))
    (up : ∀ A x, M.r A < M.r (add x A) → U (add x A) = U A + 1)
    (down : ∀ A x, M.r A = M.r (add x A) → L (add x A) = L A)
    (b x : α) : ¬ conflict M N b x := by
  rintro ⟨S,bm,xm,p,bn,xn⟩
  have c : add b (add x S) = add x (add b S) := by funext y; simp [add,or_left_comm]
  have := down (add b S) x (by omega)
  have := down (add x S) b (by rw [c]; omega)
  rw [c] at this
  have := up S b (by omega)
  have := up S x (by omega)
  rw [eq,eq] at bn xn
  omega

open EssentialIdeals SwapComponents
def withoutB (X B : Mask α) : Mask α := fun y => X y ∧ ¬ B y
def extraRules (p : α → α → Prop) (A B : Mask α) (x y : α) := p x y ∨ A x ∧ B y

theorem update (J : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (p : α → α → Prop) (A B : Mask α)
    (lo : ideal p A) (hi : ideal p (fun y => ¬ B y))
    (old : envelope M J xs p) (new : envelope M N xs (extraRules p A B))
    (X : Mask α) :
    N.r X = min (J.r (cup X A)) (J.r (withoutB X B) + sizeOfMask (cap X B) xs) := by
  have cost (S : Mask α) : diff xs X (withoutB S B) =
      diff xs (withoutB X B) S + sizeOfMask (cap X B) xs := by
    suffices ∀ t, diff t X (withoutB S B) =
        diff t (withoutB X B) S + sizeOfMask (cap X B) t from this xs
    intro t
    induction t with
    | nil => rfl
    | cons x t ih =>
      simp only [diff,sizeOfMask,tally,withoutB,cap,allItems] at *
      grind
  apply Nat.le_antisymm
  · obtain ⟨S,s,e⟩ := old.2 (cup X A)
    obtain ⟨T,t,g⟩ := old.2 (withoutB X B)
    have left : ideal (extraRules p A B) (cup S A) := by
      intro i j r h
      exact r.elim (fun v => idealsCup s lo i j v h) (fun a => Or.inr a.1)
    have right : ideal (extraRules p A B) (withoutB T B) := by
      intro i j r h
      exact r.elim (fun v => ⟨t i j v h.1,hi i j v h.2⟩) (fun a => (h.2 a.2).elim)
    have l := new.1 X _ left
    have r := new.1 X _ right
    have u : M.r (cup S A) ≤ M.r S + diff xs (cup S A) S :=
      IdealGap.lip M xs full _ _
    have v := HiddenHierarchy.mono M xs full (A := withoutB T B) (B := T) (fun _ h => h.1)
    have q : ∀ z, diff z (cup S A) S + diff z X (cup S A) = diff z (cup X A) S := by
      intro z
      induction z with
      | nil => rfl
      | cons x t ih =>
        simp only [diff,sizeOfMask,tally,cup,allItems] at *
        grind
    rw [cost] at r
    have := q xs
    omega
  · obtain ⟨S,s,e⟩ := new.2 X
    have h : ideal p S := fun i j v => s i j (.inl v)
    by_cases b : ∃ y, S y ∧ B y
    · obtain ⟨y,sy,by'⟩ := b
      have incl : Sub A S := fun i a => s i y (.inr ⟨a,by'⟩) sy
      have eq : (fun i => cup X A i ∧ allItems i ∧ ¬ S i) =
          (fun i => X i ∧ allItems i ∧ ¬ S i) := by
        funext i; unfold cup; have := incl i; grind
      have z := old.1 (cup X A) S h
      unfold diff at z e
      rw [eq] at z
      omega
    · have o : withoutB S B = S := by funext i; unfold withoutB; grind
      have := cost S
      rw [o] at this
      have := old.1 (withoutB X B) S h
      omega

theorem exactSplit (J : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (nd : xs.Nodup) (p : α → α → Prop) (A B : Mask α)
    (lo : ideal p A) (hi : ideal p (fun y => ¬ B y))
    (old : envelope M J xs p) (new : envelope M N xs (extraRules p A B))
    (Y : Mask α) (ans : answer N Y xs) :
    J.r Y = tally (fun x t => Y x ∧ takeItem J allItems x t) xs := by
  let U (S : Mask α) := J.r (withoutB S B) + sizeOfMask (cap S B) xs
  let L (S : Mask α) := J.r (cup S A)
  have up (S : Mask α) (x : α) (h : J.r S < J.r (add x S)) :
      U (add x S) = U S + 1 := by
    have fresh : ¬ S x := by
      intro a
      rw [show add x S = S by
            funext i
            exact propext ⟨fun z => z.elim (fun e => e.symm ▸ a) id,Or.inr⟩] at h
      omega
    unfold U
    by_cases b : B x
    · have same : withoutB (add x S) B = withoutB S B := by
        funext i; unfold withoutB add; grind
      rw [same]
      have inc (t : List α) (no : t.Nodup) :
          sizeOfMask (cap (add x S) B) t =
          sizeOfMask (cap S B) t + if x ∈ t then 1 else 0 := by
        induction t with
        | nil => simp [sizeOfMask,tally]
        | cons y t ih =>
          obtain ⟨a,c⟩ := List.nodup_cons.mp no
          have := ih c
          simp only [sizeOfMask,tally,cap,add,List.mem_cons] at this ⊢
          grind
      rw [inc xs nd,ite_eq_left (full x),Nat.add_assoc]
    · have sa : cap (add x S) B = cap S B := by funext i; unfold cap add; grind
      have sb : withoutB (add x S) B = add x (withoutB S B) := by
        funext i; unfold withoutB add; grind
      rw [sa,sb]
      have := Rank.smaller (A := withoutB S B) (fun _ z => z.1) h
      have := J.step x (withoutB S B)
      omega
  have down (S : Mask α) (x : α) (h : J.r S = J.r (add x S)) :
      L (add x S) = L S := by
    unfold L
    rw [show cup (add x S) A = add x (cup S A) by funext i; simp [cup,add,or_assoc]]
    have := J.diminish x S (cup S A) (fun _ z => Or.inl z)
    have := J.step x (cup S A)
    omega
  have safe := bracket J N U L (fun X => (update M N J xs full p A B lo hi old new X).trans
    (Nat.min_comm _ _)) up down
  have u := deficit J N xs full Y (fun _ => False) ans
    (fun b x _ _ bad => (safe b x bad).elim)
  have zero (t : List α) : sizeOfMask (fun _ => False) t = 0 := by
    induction t with
    | nil => rfl
    | cons x t ih => simpa [sizeOfMask,tally] using ih
  rw [zero,Nat.add_zero] at u
  apply Nat.le_antisymm u
  rw [← show J.r (seen Y xs) = J.r Y by rw [show seen Y xs = Y by funext i; simp [seen,full]],
      ← greedy_rank]
  suffices ∀ t, tally (fun x v => Y x ∧ takeItem J allItems x v) t ≤ tally (takeItem J Y) t from this xs
  intro t
  induction t with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp (h : Y x ∧ takeItem J allItems x t) : takeItem J Y x t :=
      restrict_take (fun _ _ => trivial) h.1 h.2
    simp only [tally]; split <;> split <;> grind

end
end LinearMatroid.ParallelSplit
