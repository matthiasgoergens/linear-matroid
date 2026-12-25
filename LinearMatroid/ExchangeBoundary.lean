import LinearMatroid.ImprovingCuts

/-! Decisions stable under every partial release of a reference basis. -/
namespace LinearMatroid.ExchangeBoundary
open LocalOrder Classical
noncomputable section
variable {α : Type}

def free (M : Rank α) (B V : Mask α) := pick M (fun y => B y ∧ ¬ V y) V

/-- A is U plus external challengers. No omitted cheaper challenger
has a support member in U at or beyond the current key. The winning
test transfers to *any* free superset V of U, including sets missing
some of the external challengers in A. -/
theorem stable (M : Rank α) (B U A V : Mask α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (rows : ∀ y, B y → A y → U y)
    (uv : Sub U V) (x : α) (hx : U x) (t : List α)
    (noCross : ∀ y ∈ t, ¬ A y → ∀ b, support y b → U b → b ∈ t)
    (win : free M B A x t) : free M B V x t := by
  let P := pool (fun y => B y ∧ ¬ A y) A t
  have covered (y : α) (hy : y ∈ t) : M.r (add y P) ≤ M.r P := by
    by_cases h : A y
    · have yp : P y := Or.inr ⟨hy,h⟩
      rw [show add y P = P by funext z; simp [add]; grind]
      exact Nat.le_refl _
    apply Nat.le_of_not_gt
    intro step
    apply Nat.not_lt_of_ge (span y)
    refine Rank.smaller ?_ step
    intro b hb
    by_cases a : A b
    · exact Or.inr ⟨noCross y hy h b hb (rows b (ins y b hb) a),a⟩
    exact Or.inl ⟨ins y b hb,a⟩
  have zero (s : List α) (sub : ∀ y ∈ s, y ∈ t) :
      tally (pick M P allItems) s = 0 := by
    induction s with
    | nil => rfl
    | cons y s ih =>
      have no : ¬ pick M P allItems y s := fun h =>
        Nat.not_lt_of_ge (covered y (sub y (by simp))) (Rank.smaller (fun _ z => Or.inl z) h.2)
      simp [tally,no,ih (by simp_all)]
  have eq := total M P allItems t
  rw [zero t (by simp),Nat.add_zero] at eq
  have later := total M (add x P) allItems t
  rw [show pool (add x P) allItems t = add x (pool P allItems t) by
    funext y; simp [pool,add,or_assoc]] at later
  have inc : M.r P < M.r (add x P) := win.2
  refine ⟨uv x hx, Rank.smaller (B := pool P allItems t) ?_ (by omega)⟩
  intro y hy
  rcases hy with ⟨b,v⟩ | ⟨h,_⟩
  · exact Or.inl (Or.inl ⟨b,fun a => v (uv y (rows y b a))⟩)
  · exact Or.inr ⟨h,trivial⟩

/-- A lower witness and a reversed dual lower witness give a bracket.
The equalities of membership under duality are hypotheses. -/
theorem bracket {lo hi actual dualHi dualActual : Prop}
    (left : lo → actual) (right : dualHi → dualActual)
    (dual : dualActual ↔ ¬ actual) (upper : dualHi ↔ ¬ hi) :
    (lo → actual) ∧ (actual → hi) := by grind

theorem gap (r l h lost extra cols rows : Nat)
    (low : l + lost = r) (high : h = r + extra)
    (out : lost ≤ cols) (ins : extra ≤ rows) : h - l ≤ cols + rows := by omega

/-- Forest accounting. The four indices are owned labels, sum of
external boundary sizes, free volume of solves, pending labels. -/
inductive TreeBill : Nat → Nat → Nat → Nat → Prop where
  | empty : TreeBill 0 0 0 0
  | combine {n q v t m r w u} : TreeBill n q v t → TreeBill m r w u →
      TreeBill (n+m) (q+r) (v+w) (t+u)
  | node {n q v t m d s z} : TreeBill n q v t → s ≤ 2*(t+m)+d → z ≤ d →
      TreeBill (n+m) (q+d) (v+s) z

theorem volume {n q v t : Nat} (run : TreeBill n q v t) :
    v + 2*t ≤ 2*n + 3*q := by
  induction run <;> omega

end
end LinearMatroid.ExchangeBoundary
