import LinearMatroid.ThirdDeadline

/-! Test all possible prices using a single basis with a designated
set forced to the front. Primal prices increase, the dual maximises. -/
namespace LinearMatroid.Runnable.ExchangeCuts.DeadlineProbe

variable {r : List Nat → Nat} {C E B : List Nat}

/-- At a threshold above x's old price, the forced prefix spans x
exactly when x is outside the forced basis and every nonforced
exchange partner has price at least the threshold. -/
theorem threshold (law : Lawful r) (base : Basis r C E B)
    (w : Nat → Nat) (force : Nat → Prop) [DecidablePred force]
    (opt : ∀ a z, Exchange r C E B a z →
        force a ∨ (¬ force z ∧ w z ≤ w a))
    (x t : Nat) (mem : x ∈ E) (row : ¬force x) (later : w x < t) :
    let P := E.filter (fun a => decide (force a ∨ t ≤ w a)) ++ C
    r (x :: P) ≤ r P ↔
      x ∉ B ∧ ∀ a, Exchange r C E B a x → ¬force a → t ≤ w a := by
  let level := fun a => if force a ∨ t ≤ w a then 0 else 1
  have high : level x = 1 := by simp [level,row,Nat.not_le.mpr later]
  have weak : ∀ a z, Exchange r C E B a z → level a ≤ level z := by
    intro a z e
    have := opt a z e
    unfold level
    split <;> split <;> grind
  have h := ThirdDeadline.recover law base level weak x mem
  have eq : (fun z => decide (level z < level x)) =
      (fun z => decide (force z ∨ t ≤ w z)) := by
    funext z
    rw [high]
    unfold level
    split <;> simp_all only [decide_true, decide_false] <;> grind
  rw [eq] at h
  dsimp only at h ⊢
  rw [← Nat.not_lt, ← h]
  unfold ThirdDeadline.first
  rw [high]
  constructor
  · intro no
    refine ⟨fun hb => no (.inl hb), ?_⟩
    intro a e un
    apply Classical.byContradiction
    intro bad
    exact no (.inr ⟨a,e,by simp [level,un,bad]⟩)
  · rintro ⟨hb,all⟩ (memB|⟨a,e,l⟩)
    · contradiction
    by_cases f : force a
    · simp [level,f] at l
    · simp [level,all a e f] at l

/-- Ties use the old dual order. If x improves to t and a witness
had old deadline at least t, it precedes x even after parallel moves. -/
theorem priority (old new : Nat → Nat) (increase : ∀ x, old x ≤ new x)
    (x a : Nat) (gain : old x < new x) (pred : new x ≤ old a) :
    new x < new a ∨ (new x = new a ∧ old x < old a) := by
  have := increase a
  omega
end LinearMatroid.Runnable.ExchangeCuts.DeadlineProbe
