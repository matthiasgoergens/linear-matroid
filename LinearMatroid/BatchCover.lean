import LinearMatroid.BatchGraph
import LinearMatroid.BlockCompetitors

/-! Robust independent batches. A left cover moves first. Every
uncovered two-step inequality then holds in the new starting order. -/
namespace LinearMatroid.BatchCover
open Classical ChainRange RangeUnion AnchorRounds BatchDistance BatchGraph
noncomputable section
variable {α : Type} {p s : Rel α} {a : α → Nat} {n : Nat}

/-- s contains just the exchange constraints that must survive.
A is the cover on predecessor labels. Its members cannot be heads of s. -/
theorem prepare (xs : List α) (full : ∀ x, x ∈ xs) (P : Strict p)
    (A W : Mask α) (orig : Input p n a)
    (side : ∀ y z, s y z → W y ∧ ¬W z ∧ ¬A z)
    (safe : ∀ x y z, ¬A x → p x y → s y z → a x < a z) :
    ∃ u v, Batch p (fun x z => a x < a z ∧ ¬A z) s u v := by
  let r : Rel α := fun x z => a x < a z ∧ ¬A z
  let f := fun x => if A x then 0 else a x + 1
  let g := fun x => push p f f x xs
  have low (x : α) : f x ≤ g x := (spec p f f x xs).1
  have before (x y : α) (xy : p x y) : f x ≤ g y :=
    (spec p f f y xs).2.1 x (full x) xy
  have hi (x : α) : g x ≤ a x + 1 := by
    rcases (spec p f f x xs).2.2 with e|⟨z,h,e⟩
    · change g x = f x at e
      rw [e]; unfold f; split <;> omega
    · change g x = f z at e
      have := orig.ord _ _ h
      rw [e]; unfold f; split <;> omega
  have mono (x y : α) (xy : p x y) : g x ≤ g y := by
    rcases (spec p f f x xs).2.2 with e|⟨z,h,e⟩
    · exact Nat.le_trans (Nat.le_of_eq e) (before x y xy)
    · exact Nat.le_trans (Nat.le_of_eq e) (before z y (P.tr h xy))
  have second (x y z : α) (xy : p x y) (yz : s y z) : g x < g z := by
    have l := low z
    have out := (side y z yz).2.2
    simp only [f,out,ite_false] at l
    have aux (b : α) (h : p b y) : f b < g z := by
      by_cases m : A b
      · simp [f,m]; omega
      have := safe b y z m h yz
      simp [f,m]; omega
    rcases (spec p f f x xs).2.2 with e|⟨b,h,e⟩
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) (aux x xy)
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) (aux b (P.tr h xy))
  let b := key n a g
  have I : Input (graph p r s) ((n+2)*n) b := by
    constructor
    · intro x z h
      rcases h with h|⟨h,m⟩|⟨y,h,e⟩
      · rcases Nat.eq_or_lt_of_le (mono x z h) with eq|lt
        · unfold b key; rw [eq]; exact Nat.add_lt_add_left (orig.ord x z h) _
        · exact lex lt (orig.lim x)
      · have l := low z
        simp [f,m] at l
        exact lex (show g x < g z by have := hi x; omega) (orig.lim x)
      · exact lex (second x y z h e) (orig.lim x)
    · intro x z eq
      rcases Nat.lt_trichotomy (g x) (g z) with l|e|l
      · exact False.elim (Nat.ne_of_lt (show b x < b z from lex l (orig.lim x)) eq)
      · unfold b key at eq; rw [e] at eq; exact orig.inj x z (by omega)
      · exact False.elim (Nat.ne_of_lt (show b z < b x from lex l (orig.lim z)) eq.symm)
    · intro x
      have := orig.lim x
      have := hi x
      have h : b x < (n+2)*n+0 := lex (show g x < n+2 by omega) (orig.lim x)
      exact h
  obtain ⟨u,v,_,ok⟩ := sufficient full I W (fun y z h => ⟨(side y z h).1,(side y z h).2.1⟩)
  exact ⟨u,v,ok⟩

variable {u v : α → Nat} {A : Mask α}

/-- A missed label outside the left cover that wins at the endpoint
can be switched independently of all the others. -/
theorem switch (M : Rank α)
    (h : Batch p (fun x z => a x < a z ∧ ¬A z) s u v)
    (x : α) (free : ¬A x) (lost : ¬win M (earlier a) x)
    (won : win M (earlier v) x) (S : Mask α) :
    win M (earlier (mix u v S)) x ↔ S x := by
  apply cube M h.le S x _ won
  intro w
  exact lost (Rank.smaller (fun y e => h.old y x ⟨e,free⟩) w)

open LocalOrder Freeze

/-- Scan v with C already contracted. Fundamental supports guarantee
that only W labels can be picked. Thus at most rank(C) members of W
can fail to win in the uncontracted scan. -/
theorem residual (M : Rank α) (C W : Mask α)
    (support : ∀ z, ¬W z → let D := fun y => C y ∨ s y z;
                            M.r (add z D) ≤ M.r D)
    (respect : ordered s v)
    (xs : List α) (full : ∀ x, x ∈ xs)
    (sorted : ∀ x t, (∃ pre, xs = pre ++ x::t) → ∀ y, y ∈ t ↔ v y < v x)
    (basis : sizeOfMask W xs = M.r allItems) :
    sizeOfMask (fun x => W x ∧ ¬win M (earlier v) x) xs ≤ M.r C := by
  have count (ys : List α) (suffix : ∃ pre, xs = pre ++ ys) :
      sizeOfMask (fun x => W x ∧ ¬win M (earlier v) x) ys +
        tally (pick M C allItems) ys ≤ sizeOfMask W ys := by
    induction ys with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨pre,e⟩ := suffix
      specialize ih ⟨pre ++ [x], by simp [e]⟩
      have tail := sorted x t ⟨pre,e⟩
      have imp (h : pick M C allItems x t) : W x ∧ win M (earlier v) x := by
        constructor
        · apply Classical.byContradiction; intro bad
          apply Nat.not_lt.mpr (support x bad)
          refine Rank.smaller ?_ h.2
          intro y m
          exact Or.imp id (fun l => ⟨(tail y).2 (respect y x l),trivial⟩) m
        · exact Rank.smaller (fun y l => Or.inr ⟨(tail y).2 l,trivial⟩) h.2
      simp only [sizeOfMask,tally] at *
      grind
  have t := total M C allItems xs
  rw [show pool C allItems xs = allItems by funext x; simp [pool,seen,allItems,full]] at t
  have := count xs ⟨[],rfl⟩
  omega

end
end LinearMatroid.BatchCover
