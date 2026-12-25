import LinearMatroid.InversionMatch

/-! A disagreement against the completion-ordered scan charges just
one geometric scale. Pair counts need no independence between copies. -/
namespace LinearMatroid.HiddenCube
open InversionMatch

/-- Completion of the prefix of a target's address. At larger depth
the set of prerequisite leaves shrinks. -/
def Hit (time : Nat → Nat) (i c x t : Nat) :=
  time (i+c*t) < x ∧ x ≤ time (i+t)

theorem oneScale {time : Nat → Nat} (mono : ∀ a b, a ≤ b → time b ≤ time a)
    {i c x t u : Nat} (gap : c*t ≤ u)
    (a : Hit time i c x t) (b : Hit time i c x u) : False :=
  Nat.not_lt_of_ge (Nat.le_trans b.2 (mono _ _ (Nat.add_le_add_left gap i))) a.1

/-- y is a target of a group in the child scheduled second. s is
a source of the first child. Its leaf may have further sources. -/
theorem charge {α : Type} {M : Rank α} {p q : Order α} {y s : α}
    (matchEdge : paired M p q y s) (time : Nat → Nat)
    (mono : ∀ a b, a ≤ b → time b ≤ time a)
    {i c t j leaf first : Nat}
    (endDepth : j ≤ i+c*t) (prereq : time j ≤ p.pos y)
    (source : p.pos s ≤ leaf) (inFirst : leaf ≤ first)
    (orientation : first ≤ time (i+t)) : Hit time i c leaf t :=
  ⟨Nat.lt_of_le_of_lt (Nat.le_trans (mono _ _ endDepth) prereq)
    (Nat.lt_of_lt_of_le (inversion matchEdge).1 source),Nat.le_trans inFirst orientation⟩

/-- If m disjoint target-source pairs cross a split in the wrong
direction, at least m²/2 ordered pairs do. Rows and columns are
both indexed by the matching. -/
def cells {α : Type} (t s : α → Nat) (xs ys : List α) : Nat :=
  (xs.map fun x => (ys.map fun y => if t x < s y then 1 else 0).sum).sum

theorem triangle {α : Type} (t s : α → Nat) (xs : List α)
    (edges : ∀ x ∈ xs, t x < s x) :
    xs.length * xs.length + xs.length ≤ 2 * cells t s xs xs := by
  induction xs with
  | nil => simp [cells]
  | cons x l ih =>
    have e := edges x (by simp)
    have f : ∀ y ∈ l, t y < s y := fun y m => edges y (by simp [m])
    specialize ih f
    have aux (r : List α) (sub : r ⊆ l) :
        r.length + cells t s r l ≤
        (r.map fun y => if t x < s y then 1 else 0).sum + cells t s r (x::l) := by
      induction r with
      | nil => simp [cells]
      | cons y r ind =>
        specialize ind (fun _ m => sub (List.mem_cons_of_mem _ m))
        have := f y (sub (by simp))
        simp only [cells,List.map_cons,List.sum_cons,List.length_cons] at ind ⊢
        split <;> split <;> omega
    have z := aux l (fun _ m => m)
    rw [List.length_cons,Nat.succ_mul,Nat.mul_succ]
    unfold cells at z ih ⊢
    simp only [List.map_cons,List.sum_cons,e,ite_true] at z ⊢
    omega

/-- At each depth the event indicators telescope across any list
of multiplicatively separated spacings. -/
theorem sumHits {time : Nat → Nat} (mono : ∀ a b, a ≤ b → time b ≤ time a)
    (i c x : Nat) (ts : List Nat) (sep : ts.Pairwise (fun t u => c*t ≤ u)) :
    (ts.filter (fun t => decide (time (i+c*t) < x ∧ x ≤ time (i+t)))).length ≤ 1 := by
  have z := sep.filter (fun t => decide (time (i+c*t) < x ∧ x ≤ time (i+t)))
  generalize a : ts.filter _ = l at *
  cases l with
  | nil => simp
  | cons t l =>
    cases l with
    | nil => simp
    | cons u r =>
      have e (v) (m : v ∈ t::u::r) : Hit time i c x v := by
        rw [← a] at m
        unfold Hit
        exact of_decide_eq_true (List.mem_filter.mp m).2
      exact False.elim (oneScale mono ((List.pairwise_cons.mp z).1 u (by simp))
        (e t (by simp)) (e u (by simp)))

/-- For a fixed split depth and split index there is only one
possible start and hence only one shift modulo the period. -/
theorem phase {i t k a b period : Nat} (ea : i = a + k*t) (eb : i = b + k*t) :
    a % period = b % period := by rw [show a = b by omega]
end LinearMatroid.HiddenCube
