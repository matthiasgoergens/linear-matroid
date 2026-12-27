import LinearMatroid.RowDelay

/-! The minimum extra rank that suppresses all external increments. -/
namespace LinearMatroid.SpanDelay
open Classical LocalOrder
noncomputable section
variable {α : Type}

def hits (M : Rank α) (C X : Mask α) :=
  tally (fun x t => X x ∧ pick M C allItems x t)

theorem decreases (M : Rank α) {C W : Mask α} (inc : Sub C W)
    (x : α) (t : List α) (win : pick M W allItems x t) :
    pick M C allItems x t :=
  ⟨trivial, Rank.smaller (fun y h => Or.imp_left (inc y) h) win.2⟩

/-- Contraction loses at most the rank spent, even when counting
only a designated subset of winners. -/
theorem budget (M : Rank α) {C W : Mask α} (inc : Sub C W)
    (X : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    hits M C X xs + M.r C ≤ hits M W X xs + M.r W := by
  have aux (ys : List α) : hits M C X ys + tally (pick M W allItems) ys ≤
      hits M W X ys + tally (pick M C allItems) ys := by
    unfold hits
    induction ys with
    | nil => simp [tally]
    | cons x t ih =>
      have h := decreases M inc x t
      simp only [tally]
      by_cases u : X x <;> by_cases a : pick M W allItems x t <;>
        by_cases b : pick M C allItems x t <;> simp [u,a,b] at * <;> omega
  have eq (A : Mask α) : pool A allItems xs = allItems := by
    funext x; simp [pool,seen,allItems,full]
  have c := total M C allItems xs
  have w := total M W allItems xs
  rw [eq] at c w
  have := aux xs
  omega

/-- Contract the external winners of the *original* scan. -/
theorem witness (M : Rank α) (C X : Mask α) (xs : List α) :
    ∃ W, Sub C W ∧ M.r W ≤ M.r C + hits M C X xs ∧ hits M W X xs = 0 := by
  induction xs with
  | nil => exact ⟨C,fun _ h => h,by simp [hits,tally]⟩
  | cons x t ih =>
    obtain ⟨W,s,b,z⟩ := ih
    by_cases h : X x ∧ pick M C allItems x t
    · have w : Sub W (add x W) := fun _ a => .inr a
      have no : ¬ pick M (add x W) allItems x t := by
        intro p
        have e : add x (pool (add x W) allItems t) = pool (add x W) allItems t := by
          funext y; simp [pool,add,← or_assoc]
        have := p.2
        rw [e] at this
        omega
      have zero : hits M (add x W) X t ≤ hits M W X t := by
        clear z b no h
        unfold hits
        induction t with
        | nil => simp [tally]
        | cons y t ih =>
          have imp : X y ∧ pick M (add x W) allItems y t → X y ∧ pick M W allItems y t :=
            fun a => ⟨a.1,decreases M w y t a.2⟩
          simp only [tally]
          split <;> split <;> grind
      refine ⟨add x W,fun y a => w y (s y a),?_,?_⟩
      · have := (M.step x W).2
        unfold hits at *
        rw [tally,ite_eq_left h]
        omega
      · unfold hits at *
        simp only [tally,no,and_false,ite_false,Nat.zero_add]
        omega
    · have no : ¬ (X x ∧ pick M W allItems x t) :=
        fun a => h ⟨a.1,decreases M s x t a.2⟩
      exact ⟨W,s,by simpa [hits,tally,h] using b,by simpa [hits,tally,no] using z⟩

theorem exactPrice (M : Rank α) (C X : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    ∃ W, Sub C W ∧ hits M W X xs = 0 ∧
      M.r W = M.r C + hits M C X xs ∧
      ∀ V, Sub C V → hits M V X xs = 0 → M.r W ≤ M.r V := by
  obtain ⟨W,s,b,z⟩ := witness M C X xs
  have := budget M s X xs full
  refine ⟨W,s,z,by omega,?_⟩
  intro V v h
  have := budget M v X xs full
  omega

/-- A common shield for all marked labels, using only guaranteed
unmarked predecessors A x. The base contractions are part of W. -/
def shields (M : Rank α) (W X : Mask α) (A : α → Mask α) :=
  ∀ x, X x → M.r (add x (Freeze.join W (A x))) ≤ M.r (Freeze.join W (A x))

def valid (A : α → Mask α) (X : Mask α) (xs : List α) :=
  ∀ x t, (∃ s, xs = s ++ x::t) → X x → ∀ y, A x y → y ∈ t

theorem noHits (M : Rank α) (W X : Mask α) (A : α → Mask α) (xs : List α)
    (safe : shields M W X A) (order : valid A X xs) :
    hits M W X xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have tail : valid A X t := by
      rintro y l ⟨s,h⟩
      exact order y l ⟨x::s,by simp [h]⟩
    have no : ¬ (X x ∧ pick M W allItems x t) := by
      intro p
      apply Nat.not_lt_of_ge (safe x p.1)
      refine Rank.smaller ?_ p.2.2
      intro y h
      exact Or.imp_right (fun a => ⟨order x t ⟨[],rfl⟩ p.1 y a,trivial⟩) h
    unfold hits at *
    simp [tally,no,ih tail]

/-- If no marked item wins then, in every prefix, one may skip
them all when computing rank. -/
theorem skipHits (M : Rank α) (W X : Mask α) (xs : List α)
    (none : hits M W X xs = 0) :
    M.r (pool W (fun y => ¬ X y) xs) = M.r (pool W allItems xs) := by
  have count : tally (pick M W allItems) xs ≤ tally (pick M W (fun y => ¬ X y)) xs := by
    unfold hits at none
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      rw [tally] at none
      have zero := (Nat.add_eq_zero_iff.mp none)
      have tailCount := ih zero.2
      simp only [tally]
      split
      next w =>
        have nx : ¬ X x := by
          intro h
          have := zero.1
          rw [ite_eq_left (And.intro h w)] at this
          contradiction
        have a : pick M W (fun y => ¬ X y) x t :=
          ⟨nx,Rank.smaller (fun _ h => Or.imp_right (fun s => ⟨s.1,trivial⟩) h) w.2⟩
        rw [ite_eq_left a]
        omega
      next => omega
  have a := total M W allItems xs
  have b := total M W (fun y => ¬ X y) xs
  have c := total M (pool W (fun y => ¬ X y) xs) allItems xs
  have eq : pool (pool W (fun y => ¬ X y) xs) allItems xs = pool W allItems xs := by
    funext y; simp [pool,seen,allItems]; grind
  rw [eq] at c
  omega

/-- A completion introducing no extra unmarked predecessors
can be used to construct a universal shield. -/
theorem fromOrder (M : Rank α) (W X : Mask α) (A : α → Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (none : hits M W X xs = 0)
    (early : ∀ x t, (∃ s, xs = s ++ x::t) → X x → ∀ y ∈ t, ¬ X y → A x y) :
    shields M W X A := by
  intro x hx
  obtain ⟨s,t,h⟩ := List.append_of_mem (full x)
  have zero : hits M W X (x::t) = 0 := by
    have aux (l : List α) : hits M W X (l ++ x::t) = 0 → hits M W X (x::t) = 0 := by
      induction l with
      | nil => exact id
      | cons y l ih =>
        intro p; exact ih (Nat.add_eq_zero_iff.mp p).2
    exact aux s (by rw [← h]; exact none)
  unfold hits at zero
  rw [tally] at zero
  have z := Nat.add_eq_zero_iff.mp zero
  apply Nat.le_of_not_gt
  intro inc
  have gain : M.r (pool W (fun y => ¬ X y) t) <
      M.r (add x (pool W (fun y => ¬ X y) t)) := by
    refine Rank.smaller ?_ inc
    exact fun y a => Or.imp_right (fun b => early x t ⟨s,h⟩ hx y b.1 b.2) a
  have mono := total M (add x (pool W (fun y => ¬ X y) t)) allItems t
  have eq : pool (add x (pool W (fun y => ¬ X y) t)) allItems t =
      add x (pool W allItems t) := by
    funext y; simp [pool,seen,add,allItems]; grind
  rw [eq] at mono
  have skip := skipHits M W X t z.2
  have win : pick M W allItems x t := ⟨trivial,by omega⟩
  have := z.1
  rw [ite_eq_left (And.intro hx win)] at this
  contradiction

end
end LinearMatroid.SpanDelay
