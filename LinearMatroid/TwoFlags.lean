import LinearMatroid.InversionMatch
import LinearMatroid.LaminarScreen

/-! Slots are the dots of two arbitrary reference orders. Each label
may use a slot weakly earlier in *both* coordinates. -/
namespace LinearMatroid.TwoFlags
open Classical InversionMatch LocalOrder
noncomputable section
variable {α : Type} (M : Rank α) (p q : Order α)

def reaches (S : Mask α) (x : α) :=
  ∃ y, dot M p q x y ∧ ∃ z, S z ∧ p.pos x ≤ p.pos z ∧ q.pos y ≤ q.pos z

def before (i j : Nat) : Mask α := fun z => p.pos z < i ∨ q.pos z < j

/-- If a row's dot is missed, its rank contribution survives contracting
the whole test set. -/
theorem survives (S : Mask α) (x : α) (t : List α)
    (ord : ∀ y, y ∈ t ↔ p.pos y < p.pos x)
    (w : takeItem M allItems x t) (no : ¬ reaches M p q S x) :
    pick M S allItems x t := by
  have a : win M p x := Rank.smaller (fun y v => ⟨(ord y).mpr v,trivial⟩) w.2
  obtain ⟨y,d⟩ := existsDot a q
  refine ⟨trivial,Rank.smaller ?_ d.1⟩
  rintro z (s|⟨v,_⟩)
  · change p.pos z < p.pos x ∨ q.pos z < q.pos y
    by_cases b : p.pos x ≤ p.pos z
    · exact .inr (Nat.lt_of_not_ge fun c => no ⟨y,d,z,s,b,c⟩)
    exact .inl (Nat.lt_of_not_ge b)
  exact .inl ((ord z).mp v)

/-- For a union of the two prefixes the converse holds. -/
theorem exactSlot (i j : Nat) (x : α) (t : List α)
    (ord : ∀ y, y ∈ t ↔ p.pos y < p.pos x)
    (a : reaches M p q (before p q i j) x) :
    ¬pick M (before p q i j) allItems x t := by
  obtain ⟨y,d,z,s,l,r⟩ := a
  intro w
  rcases s with h|h
  · have b : before p q i j x := .inl (Nat.lt_of_le_of_lt l h)
    have e : add x (pool (before p q i j) allItems t) =
        pool (before p q i j) allItems t := by
      funext u; simp only [add,pool]; grind
    have := w.2
    rw [e] at this
    omega
  apply d.2
  apply Rank.smaller _ w.2
  rintro u (v|v)
  · exact .inr ⟨(ord u).mpr v,trivial⟩
  exact .inl (.inr (by omega))

variable (xs : List α) (full : ∀ x, x ∈ xs)
    (sorted : ∀ x t, (∃ a, xs = a ++ x::t) → ∀ y, y ∈ t ↔ p.pos y < p.pos x)
include full sorted

theorem hall (S : Mask α) : M.r S ≤ sizeOfMask (reaches M p q S) xs := by
  have aux (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      tally (takeItem M allItems) ys ≤
        sizeOfMask (reaches M p q S) ys + tally (pick M S allItems) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a++[x],by simp [e]⟩
      have := survives M p q S x t (sorted x t ⟨a,e⟩)
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have eq := total M S allItems xs
  rw [show pool S allItems xs = seen allItems xs by funext x; simp [pool,seen,full,allItems],
      ← greedy_rank] at eq
  have := aux xs ⟨[],rfl⟩
  omega

theorem tight (i j : Nat) :
    sizeOfMask (reaches M p q (before p q i j)) xs = M.r (before p q i j) := by
  let S := before p q i j
  have aux (ys : List α) (tail : ∃ a, xs = a ++ ys) :
      sizeOfMask (reaches M p q S) ys + tally (pick M S allItems) ys ≤
        tally (takeItem M allItems) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := tail
      specialize ih ⟨a++[x],by simp [e]⟩
      have o := sorted x t ⟨a,e⟩
      have b (w : reaches M p q S x) : ¬pick M S allItems x t := exactSlot M p q i j x t o w
      have c (w : reaches M p q S x) : takeItem M allItems x t := by
        obtain ⟨y,d,_⟩ := w
        exact ⟨trivial,Rank.smaller (fun u v => (o u).mp v.1) (source d)⟩
      have g (w : pick M S allItems x t) : takeItem M allItems x t :=
        ⟨trivial,Rank.smaller (fun _ v => .inr v) w.2⟩
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have eq := total M S allItems xs
  rw [show pool S allItems xs = seen allItems xs by funext x; simp [pool,seen,full,allItems],
      ← greedy_rank] at eq
  have := aux xs ⟨[],rfl⟩
  exact Nat.le_antisymm (by change sizeOfMask (reaches M p q S) xs ≤ M.r S; omega)
    (hall M p q xs full sorted S)
end
end LinearMatroid.TwoFlags

namespace LinearMatroid.TwoFlags
open InversionMatch
variable {α : Type} (M : Rank α) (p q : Order α)

/-- S is the flat of earlier items. If the flat has a grid description
through the row before x, the dot of x must point outside that flat. -/
theorem front (xs : List α) (full : ∀ z, z ∈ xs) (S : Mask α) (x : α) (j : Nat)
    (outside : M.r S < M.r (add x S))
    (inside : Sub (rect p q x j) S) (eq : M.r (rect p q x j) = M.r S) :
    ∃ y, dot M p q x y ∧ ¬S y := by
  have w : win M p x := Rank.smaller (fun z v => inside z (.inl v)) outside
  obtain ⟨y,d⟩ := existsDot w q
  refine ⟨y,d,?_⟩
  intro sy
  have a : live M p q x j := Rank.smaller inside outside
  have b : j ≤ q.pos y := Nat.le_of_not_gt (fun v => d.2 (earlier v a))
  have sub : Sub (rect p q x j) (rect q p y (p.pos x)) := by
    rintro z (v|v)
    · exact .inr v
    exact .inl (Nat.lt_of_lt_of_le v b)
  have z := Rank.smaller sub (transpose d).1
  have next : Sub (add y (rect p q x j)) S := by
    rintro u (rfl|v)
    · exact sy
    exact inside u v
  have := LaminarScreen.rankMono M xs full next
  omega
end LinearMatroid.TwoFlags
