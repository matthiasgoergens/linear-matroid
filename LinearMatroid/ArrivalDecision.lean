import LinearMatroid.ExchangeWindow

/-! Deciding a single membership from a suffix containing its possible
exchange partners. The suffix may be different for every tested label. -/
namespace LinearMatroid.ArrivalDecision
open InversionMatch DotCells ParallelScores Freeze HiddenHierarchy LocalOrder
variable {α : Type}

theorem test (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p : Order α) (b : α) (S : Mask α)
    (late : ∀ z, S z → win M p z → p.pos b ≤ p.pos z)
    (self : S b)
    (cover : ∀ z, fund M p z b → ¬ win M p z → S z) :
    win M p b ↔ M.r (fun z => ¬ S z) < M.r (add b (fun z => ¬ S z)) := by
  let A : Mask α := fun z => ¬ S z
  let W : Mask α := fun z => win M p z ∧ z ≠ b
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro h
    apply Classical.byContradiction
    intro no
    let C := canonical xs full M p
    have sub : Sub (fund M p b) A := by
      intro z hz sz
      have eq := p.inj (Nat.le_antisymm (C.early b z hz) (late z sz hz.1))
      exact no (eq ▸ hz.1)
    exact Nat.not_lt_of_ge (C.span b) (Rank.smaller sub h)
  intro w
  have bb : fund M p b b := by
    apply Classical.byContradiction
    intro no
    let C := canonical xs full M p
    have sub : Sub (fund M p b) (before p b) := by
      intro z hz
      have l := C.early b z hz
      exact Nat.lt_of_le_of_ne l (fun eq => no (p.inj eq ▸ hz))
    exact Nat.not_lt_of_ge (C.span b) (Rank.smaller sub w)
  have sp (z : α) (a : A z) : M.r (add z W) ≤ M.r W := by
    by_cases h : win M p z
    · have mem : W z := ⟨h,fun eq => a (eq ▸ self)⟩
      rw [show add z W = W by funext i; simp only [add]; grind]
      exact Nat.le_refl _
    exact Nat.le_of_not_gt (fun t => a (cover z ⟨w,t⟩ h))
  have zero (l : List α) : tally (pick M W A) l = 0 := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      have no : ¬pick M W A z l := fun h => Nat.not_lt_of_ge (sp z h.1)
        (Rank.smaller (fun _ u => Or.inl u) h.2)
      simp [tally,no,ih]
  have eq := total M W A xs
  rw [zero,Nat.add_zero] at eq
  have le := mono M xs full (A := add b W) (B := add b (pool W A xs))
    (fun _ h => h.imp_right Or.inl)
  apply Rank.smaller (B := pool W A xs) (fun z a => Or.inr ⟨full z,a⟩)
  exact Nat.lt_of_lt_of_le (eq ▸ bb.2 : M.r (pool W A xs) < M.r (add b W)) le

theorem decision (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p : Order α) (b : α) (S : Mask α)
    (late : ∀ z, S z → p.pos b ≤ p.pos z)
    (self : S b)
    (cover : ∀ z, fund M p z b → ¬ win M p z → S z) :
    win M p b ↔ M.r (fun z => ¬ S z) < M.r (add b (fun z => ¬ S z)) :=
  test M xs full p b S (fun z h _ => late z h) self cover

open Classical in
/-- The search can omit settled losers, even if they arrive earlier.
Settled winners belong on the contracting side of the rank test. -/
theorem projected (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p : Order α) (b : α) (U S : Mask α) (live : U b)
    (late : ∀ z, S z → p.pos b ≤ p.pos z)
    (self : S b)
    (cover : ∀ z, U z → fund M p z b → ¬ win M p z → S z) :
    let A := fun z => if U z then ¬ S z else win M p z
    win M p b ↔ M.r A < M.r (add b A) := by
  classical
  let T := fun z => (U z ∧ S z) ∨ (¬ U z ∧ ¬ win M p z)
  have a := test M xs full p b T
    (fun z hz w => late z ((hz.resolve_right (fun h => h.2 w)).2))
    (.inl ⟨live,self⟩) (by
      intro z e l
      by_cases u : U z
      · exact .inl ⟨u,cover z u e l⟩
      exact .inr ⟨u,l⟩)
  simpa only [show (fun z => ¬ T z) = (fun z => if U z then ¬ S z else win M p z) by
    funext z; by_cases u : U z <;> simp [T,u]] using a

theorem window (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (p q : Order α) (b : α) (C : Mask α) (self : C b)
    (closed : ∀ z i, fund M q z i → p.pos b ≤ p.pos i → (C i ↔ C z)) :
    let S := fun z => p.pos b ≤ p.pos z ∧ C z
    win M p b ↔ M.r (fun z => ¬ S z) < M.r (add b (fun z => ¬ S z)) := by
  apply decision M xs full p b _ (fun _ a => a.1) ⟨Nat.le_refl _,self⟩
  intro z hz lose
  exact ⟨(canonical xs full M p).early z b hz,
    ExchangeWindow.connected M xs full p q b z hz lose C self
      (fun x i h l _ => closed x i h l)⟩

end LinearMatroid.ArrivalDecision
