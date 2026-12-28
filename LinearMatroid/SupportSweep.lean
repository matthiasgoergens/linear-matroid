import LinearMatroid.LaminarScreen
import LinearMatroid.PredecessorForest

/-! Compress a sorted list modulo arbitrary certified predecessors.
An extra fixed mask can include temporarily contracted labels. -/
namespace LinearMatroid.SupportSweep
open Classical Freeze HiddenFrame LaminarScreen
noncomputable section
variable {α : Type}

def past (D : α → Mask α) (t : List α) : Mask α :=
  fun y => ∃ z ∈ t, y = z ∨ D z y

def before (D : α → Mask α) (x : α) (t : List α) := join (past D t) (D x)

/-- The new proof of dependence names only strictly cheaper labels. -/
theorem earlier (lt : α → α → Prop) (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (D : α → Mask α) (x : α) (t : List α)
    (cert : ∀ z ∈ x :: t, ∀ y, D z y → lt y z)
    (cheap : ∀ z ∈ t, lt z x) : Sub (before D x t) (fun y => lt y x) := by
  intro y h
  rcases h with ⟨z,m,rfl|p⟩ | p
  · exact cheap y m
  · exact tr y z x (cert z (by simp [m]) y p) (cheap z m)
  · exact cert x (by simp) y p

def debit (M : Rank α) (A T : Mask α) (D : α → Mask α) (x : α) (t : List α) :=
  ¬ Sp M (join A (before D x t)) x ∧
    Sp M (join (join A (before D x t)) T) x

/-- Total charges are at most the initial marginal rank of T, even
when enlarging the background for free before each test. -/
theorem ledger (M : Rank α) (univ : List α) (full : ∀ x, x ∈ univ)
    (A T : Mask α) (D : α → Mask α) (xs : List α) :
    tally (debit M A T D) xs + M.r (join (join A (past D xs)) T) + M.r A ≤
      M.r (join A T) + M.r (join A (past D xs)) := by
  induction xs with
  | nil =>
    rw [show join A (past D []) = A by funext y; simp [join,past]]
    simp [tally,Nat.add_comm]
  | cons x t ih =>
    let U := join A (before D x t)
    have sub : Sub (join A (past D t)) U :=
      fun _ e => e.imp_right Or.inl
    have h := dr M univ full sub T
    have m := M.diminish x U (join U T) (fun _ a => .inl a)
    rw [show join A (past D (x::t)) = add x U by
          funext y; simp only [U,before,join,past,add,List.mem_cons]; grind,
        show join (add x U) T = add x (join U T) by funext y; simp [join,add,or_assoc],
        tally]
    split
    · next p =>
        change ¬ (M.r (add x U) ≤ M.r U) ∧ M.r (add x (join U T)) ≤ M.r (join U T) at p
        omega
    · omega

theorem budget (M : Rank α) (univ : List α) (full : ∀ x, x ∈ univ)
    (A T : Mask α) (D : α → Mask α) (xs : List α) :
    tally (debit M A T D) xs + M.r A ≤ M.r (join A T) := by
  have := ledger M univ full A T D xs
  have _h := rankMono M univ full (U := join A (past D xs))
      (V := join (join A (past D xs)) T) (fun _ h => .inl h)
  omega

/-- Keep a candidate locally if it raises rank even given the outgoing
support. Otherwise pass it up exactly when the cheaper context alone
does not span it. -/
def keep (M : Rank α) (A S : Mask α) (D : α → Mask α) (x : α) (t : List α) :=
  ¬ Sp M (join (join A S) (before D x t)) x

theorem keepBudget (M : Rank α) (univ : List α) (full : ∀ x, x ∈ univ)
    (A S T : Mask α) (D : α → Mask α) (xs : List α)
    (support : ∀ x ∈ xs, Sp M (join (join A (D x)) T) x) :
    tally (keep M A S D) xs + M.r (join A S) ≤ M.r (join (join A S) T) := by
  have eq : tally (keep M A S D) xs = tally (debit M (join A S) T D) xs := by
    induction xs with
    | nil => rfl
    | cons x t ih =>
      have s : Sp M (join (join (join A S) (before D x t)) T) x :=
        up (support x (by simp)) (by intro y; simp only [join,before]; grind)
      rw [tally,tally,ih (fun y m => support y (by simp [m]))]
      simp [keep,debit,s]
      split <;> simp_all
  rw [eq]
  exact budget M univ full (join A S) T D xs

theorem classify (M : Rank α) (A S P : Mask α) (D : α → Mask α) (x : α) (t : List α)
    (prior : Sub (before D x t) P) :
    keep M A S D x t ∨ debit M A S D x t ∨ Sp M (join A P) x := by
  by_cases a : Sp M (join A (before D x t)) x
  · exact .inr (.inr (up a (fun _ h => h.imp_right (prior _))))
  by_cases b : Sp M (join (join A (before D x t)) S) x
  · exact .inr (.inl ⟨a,b⟩)
  exact .inl fun s => b (up s (by intro y; simp only [join]; grind))

end
end LinearMatroid.SupportSweep
