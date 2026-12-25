import LinearMatroid.ThresholdList

/-! Disagreements on a sorted sample force incompatible slots outside it. -/
namespace LinearMatroid.ChainConflicts
open Classical ThresholdList SharedSample
noncomputable section
variable {α : Type} {A B S : Mask α} {r s : α → α → Prop}

def clash (S : Mask α) (le r s : α → α → Prop) (x : α) :=
  ¬S x ∧ ∃ y z, S y ∧ S z ∧ r y x ∧ s x z ∧ le z y

theorem mono {u : List α} {f g : α → List α → Prop}
    (h : ∀ x t, (∃ l, u = l ++ x::t) → f x t → g x t) :
    tally f u ≤ tally g u := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have tail := ih (fun y v e => h y v (by obtain ⟨l,rfl⟩ := e; exact ⟨x::l,rfl⟩))
    have := h x t ⟨[],rfl⟩
    simp only [tally]
    grind

/-- Use a B-order with off-chain winners as late as allowed by their
chain partners, and off-chain losers last. Lists are expensive first. -/
theorem directed (M : Rank α) (A B S : Mask α) (le r s : α → α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (basis : M.r (frozen A S) + sizeOfMask (fun y => A y ∧ S y) xs = M.r allItems)
    (wins : ∀ x t, (∃ l, xs = l ++ x::t) → S x → takeItem M allItems x t → B x)
    (support : ∀ x t, (∃ l, xs = l ++ x::t) → violates M A S x t →
      ∃ y, S y ∧ r y x ∧ y ∉ t)
    (internal : ∀ x t, (∃ l, xs = l ++ x::t) → S x →
      ∀ y, S y → r y x → y ∈ t)
    (latest : ∀ x t, (∃ l, xs = l ++ x::t) → ¬S x →
      ∀ y, S y → y ∉ t → ∃ z, S z ∧ s x z ∧ le z y) :
    sizeOfMask (fun x => S x ∧ A x ∧ ¬B x) xs ≤ sizeOfMask (clash S le r s) xs := by
  refine Nat.le_trans (mono ?_) (Nat.le_trans (witnesses M A S xs full basis) (mono ?_))
  · exact fun x t h a => ⟨a.1,a.2.1,fun w => a.2.2 (wins x t h a.1 w)⟩
  · intro x t h a
    obtain ⟨y,sy,e,out⟩ := support x t h a
    have off : ¬ S x := fun sx => out (internal x t h sx y sy e)
    obtain ⟨z,sz,g,d⟩ := latest x t h off y sy out
    exact ⟨off,y,z,sy,sz,e,g,d⟩

theorem perm {u v : List α} (e : u.Perm v) (C : Mask α) :
    sizeOfMask C u = sizeOfMask C v := by
  unfold sizeOfMask
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [tally,ih]
  | swap => simp only [tally]; omega
  | trans _ _ a b => exact a.trans b

theorem both (xs ys : List α) (e : xs.Perm ys) (le : α → α → Prop)
    (side : ∀ x y, r x y → A x ∧ ¬ A y)
    (left : sizeOfMask (fun x => S x ∧ A x ∧ ¬B x) xs ≤ sizeOfMask (clash S le r s) xs)
    (right : sizeOfMask (fun x => S x ∧ B x ∧ ¬A x) ys ≤ sizeOfMask (clash S le s r) ys) :
    sizeOfMask (fun x => S x ∧ ¬(A x ↔ B x)) xs ≤
      sizeOfMask (fun x => clash S le r s x ∨ clash S le s r x) xs := by
  rw [← perm e, ← perm e] at right
  have sum := Nat.add_le_add left right
  suffices aux : ∀ u : List α,
      sizeOfMask (fun x => S x ∧ ¬(A x ↔ B x)) u =
        sizeOfMask (fun x => S x ∧ A x ∧ ¬B x) u + sizeOfMask (fun x => S x ∧ B x ∧ ¬A x) u ∧
      sizeOfMask (fun x => clash S le r s x ∨ clash S le s r x) u =
        sizeOfMask (clash S le r s) u + sizeOfMask (clash S le s r) u by
    rw [(aux xs).1,(aux xs).2]
    exact sum
  intro u
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons x t ih =>
    have dis (a : clash S le r s x) (b : clash S le s r x) : False := by
      obtain ⟨_,y,_,_,_,i,_⟩ := a
      obtain ⟨_,_,z,_,_,_,j,_⟩ := b
      exact (side y x i).2 (side x z j).1
    unfold sizeOfMask at ih ⊢
    simp only [tally]
    grind

end
end LinearMatroid.ChainConflicts

namespace LinearMatroid.ChainConflicts
open Classical
noncomputable section
variable {β : Type}

/-- One vote per conflicting pair at this row, at a chain index between
the incompatible slots. Either reply prunes at least half the votes. -/
theorem median (votes : List β) (index : β → Nat)
    (ord : votes.Pairwise (fun a b => index a ≤ index b))
    (nonempty : votes ≠ []) :
    ∃ b ∈ votes, ∀ (survives : Mask β),
      ((∀ a ∈ votes, survives a → index a < index b) ∨
       (∀ a ∈ votes, survives a → index b < index a)) →
      2 * sizeOfMask survives votes ≤ votes.length := by
  let l := votes.take (votes.length/2)
  have eq := List.take_append_drop (votes.length/2) votes
  change l ++ _ = votes at eq
  have hl : l.length = votes.length/2 := by simp [l]; omega
  generalize votes.drop (votes.length/2) = t at eq
  have len := congrArg List.length eq
  cases t with
  | nil =>
    simp at len
    exact False.elim (nonempty (List.eq_nil_of_length_eq_zero (by omega)))
  | cons x u =>
    simp only [List.length_append,List.length_cons] at len
    rw [← eq,List.pairwise_append,List.pairwise_cons] at ord
    refine ⟨x,by rw [← eq]; simp,?_⟩
    intro f h
    have cap (ys : List β) : sizeOfMask f ys ≤ ys.length := by
      unfold sizeOfMask
      induction ys with
      | nil => exact Nat.le_refl _
      | cons a t ih => simp only [tally,List.length_cons]; split <;> omega
    have zero (ys : List β) (z : ∀ a ∈ ys, ¬f a) : sizeOfMask f ys = 0 := by
      unfold sizeOfMask
      induction ys with
      | nil => rfl
      | cons a t ih =>
        rw [tally,ite_eq_right (z a (by simp)),ih (fun b m => z b (by simp [m])),Nat.zero_add]
    have cat (ys zs : List β) :
        sizeOfMask f (ys ++ zs) = sizeOfMask f ys + sizeOfMask f zs := by
      unfold sizeOfMask
      induction ys with
      | nil => simp [tally]
      | cons a t ih => simp only [List.cons_append,tally,ih,Nat.add_assoc]
    rw [← eq] at h
    have nx : ¬ f x := by
      intro fx
      rcases h with g|g <;> exact Nat.lt_irrefl _ (g x (by simp) fx)
    have split : sizeOfMask f votes = sizeOfMask f l + sizeOfMask f u := by
      rw [← eq,cat]; unfold sizeOfMask; simp only [tally,ite_eq_right nx,Nat.zero_add]
    rcases h with g|g
    · have z := zero u (fun a m fa =>
        Nat.not_lt_of_ge (ord.2.1.1 a m) (g a (by simp [m]) fa))
      have := cap l
      omega
    · have z := zero l (fun a m fa =>
        Nat.not_lt_of_ge (ord.2.2 a m x (by simp)) (g a (by simp [m]) fa))
      have := cap u
      omega

end
end LinearMatroid.ChainConflicts
