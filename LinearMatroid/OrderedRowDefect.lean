import LinearMatroid.RowDefect

/-! Simultaneous mistakes with comparisons. P is the strict transitive
closure of known cheaper-than relations. Lists are expensive first. -/
namespace LinearMatroid.OrderedRowDefect
open Classical
noncomputable section
variable {α : Type} (P : α → α → Prop)
def Valid (xs : List α) := xs.Pairwise (fun x y => ¬ P x y)
def Ideal (xs : List α) := ∀ x ∈ xs, ∀ y, P y x → y ∈ xs
def shadow (R : Mask α) : Mask α := fun y => R y ∨ ∃ z, R z ∧ P z y
variable (M : Rank α) (rows : α → Mask α → Prop)

-- The first argument of rows marks the only candidate for each test.
def bad (x : α) (t : List α) : Prop :=
  (∃ R, rows x R ∧ R x ∧ ∀ y ∈ t, ¬ R y) ∧ ¬ takeItem M allItems x t

theorem pad (a t : List α) :
    tally (bad M rows) t ≤ tally (bad M rows) (a ++ t) := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    rw [List.cons_append,tally]
    omega

inductive Chain : Mask α → Nat → Prop where
  | nil (U) : Chain U 0
  | step {U R : Mask α} {x : α} {k : Nat} (row : rows x R) (hit : R x) (fresh : ¬ U x)
      (minimal : ∀ y, R y → ¬ P y x)
      (dep : let D := fun y => ¬ U y ∧ ¬ shadow P R y
             M.r (add x D) ≤ M.r D)
      (prev : Chain (fun y => U y ∨ shadow P R y) k) : Chain U (k+1)

theorem extract (irr : ∀ x, ¬ P x x) (xs : List α) (v : Valid P xs) (down : Ideal P xs)
    (U : Mask α) (ok : ∀ y ∈ xs, ¬ U y) :
    Chain P M rows U (tally (bad M rows) xs) := by
  induction xs generalizing U with
  | nil => exact .nil _
  | cons x t ih =>
    obtain ⟨before,vt⟩ := List.pairwise_cons.mp v
    have dt : Ideal P t := by
      intro y hy z h
      have m := down y (by simp [hy]) z h
      exact (List.mem_cons.mp m).resolve_left (by rintro rfl; exact before y hy h)
    have safe (y) (hy : y ∈ t) := ok y (by simp [hy])
    rw [tally]
    split
    next hb =>
      obtain ⟨⟨R,r,h,avoid⟩,lose⟩ := hb
      have clear (y) (hy : y ∈ t) : ¬ shadow P R y := by
        rintro (e|⟨z,hz,p⟩)
        · exact avoid y hy e
        · exact avoid z (dt y hy z p) hz
      rw [Nat.add_comm]
      refine .step r h (ok x (by simp)) ?_ ?_ (ih vt dt _ ?_)
      · intro y hy p
        have m := down x (by simp) y p
        exact avoid y ((List.mem_cons.mp m).resolve_left (by rintro rfl; exact irr _ p)) hy
      · apply Nat.le_of_not_gt
        intro gain
        exact lose ⟨trivial,Rank.smaller (fun y hy => ⟨safe y hy.1,clear y hy.1⟩) gain⟩
      · exact fun y hy => not_or_intro (safe y hy) (clear y hy)
    next => simpa using ih vt dt U safe

theorem realise (tr : ∀ x y z, P x y → P y z → P x z)
    (E : List α) (uniq : E.Nodup) (full : ∀ x, x ∈ E) (ord : Valid P E)
    {U : Mask α} {k : Nat} (c : Chain P M rows U k) :
    ∃ xs : List α, xs.Nodup ∧ Valid P xs ∧ (∀ y, y ∈ xs ↔ ¬ U y) ∧
      k ≤ tally (bad M rows) xs := by
  induction c with
  | nil U =>
    exact ⟨E.filter (fun y => decide (¬ U y)), uniq.filter _, List.Pairwise.filter _ ord,
      by simp [full], Nat.zero_le _⟩
  | @step U R x k row hit fresh minimal dep prev ih =>
    obtain ⟨t,nd,vt,mem,lb⟩ := ih
    let S := shadow P R
    have sx : S x := Or.inl hit
    have after (y z) (hy : S y) (p : P y z) : S z := by
      rcases hy with h|⟨u,hu,q⟩
      · exact .inr ⟨y,h,p⟩
      · exact .inr ⟨u,hu,tr _ _ _ q p⟩
    have first (y) (hy : S y) : ¬ P y x := by
      rcases hy with h|⟨u,hu,q⟩
      · exact minimal y h
      · exact fun p => minimal u hu (tr _ _ _ q p)
    let a := E.filter (fun y => decide (¬ U y ∧ S y ∧ y ≠ x))
    have ma (y) : y ∈ a ↔ ¬ U y ∧ S y ∧ y ≠ x := by simp [a,full]
    have eq : seen allItems t = (fun y => ¬ U y ∧ ¬ shadow P R y) := by
      funext y
      simp [seen,allItems,mem,not_or]
    have b : bad M rows x t := by
      refine ⟨⟨R,row,hit,fun y hy h => (mem y).mp hy (.inr (.inl h))⟩,?_⟩
      intro h
      have g := h.2
      rw [eq] at g
      exact Nat.not_lt_of_ge dep g
    have cross (y) (hy : S y) (z) (hz : z ∈ t) : ¬ P y z :=
      fun p => (mem z).mp hz (.inr (after y z hy p))
    refine ⟨a ++ x::t,?_,?_,?_,Nat.le_trans ?_ (pad M rows a (x::t))⟩
    · apply List.nodup_append.mpr
      refine ⟨uniq.filter _, List.nodup_cons.mpr ⟨fun h => (mem x).mp h (.inr sx),nd⟩,?_⟩
      intro y hy z ht e
      subst z
      obtain ⟨_,r,ne⟩ := (ma y).mp hy
      exact (mem y).mp ((List.mem_cons.mp ht).resolve_left ne) (.inr r)
    · apply List.pairwise_append.mpr
      refine ⟨List.Pairwise.filter _ ord,List.pairwise_cons.mpr ⟨cross x sx,vt⟩,?_⟩
      intro y hy z hz
      have r := ((ma y).mp hy).2.1
      rcases List.mem_cons.mp hz with rfl|h
      · exact first y r
      · exact cross y r z h
    · intro y
      simp only [List.mem_append,List.mem_cons,ma,mem]
      unfold S at *
      grind
    · rw [tally,ite_eq_left b]
      omega
-- Each label in a row is exposed when all its earlier blockers lie in H.
def marked (family : Mask α → Prop) (H : Mask α) (x : α) (S : Mask α) :=
  ∃ R, family R ∧ R x ∧ S = add x (fun y => R y ∧ ¬ H y)

theorem exposure (family : Mask α → Prop) (H : Mask α) (x : α) (t : List α)
    (fresh : x ∉ t) :
    bad M (marked family H) x t ↔
      (∃ R, family R ∧ R x ∧ ∀ y ∈ t, R y → H y) ∧ ¬ takeItem M allItems x t := by
  unfold bad
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,⟨R,r,h,rfl⟩,_,avoid⟩
    exact ⟨R,r,h,fun y hy mem => Classical.byContradiction fun e =>
      avoid y hy (.inr ⟨mem,e⟩)⟩
  · rintro ⟨R,r,h,cost⟩
    refine ⟨_,⟨R,r,h,rfl⟩,.inl rfl,?_⟩
    rintro y hy (rfl|⟨m,ne⟩)
    · exact fresh hy
    · exact ne (cost y hy m)

/-- Cumulative nomination scores. A single recurrence covers arbitrary
integer capacities and an initial set of exceptional labels. -/
theorem growth (h : Nat → Nat) (a rounds z : Nat) (pos : 2 ≤ a)
    (step : ∀ i, i < rounds → h (i+1) ≤ a * h i + z) :
    h rounds + z ≤ a^rounds * (h 0 + z) := by
  induction rounds with
  | zero => simp
  | succ d ih =>
    have := step d (by omega)
    specialize ih (fun i e => step i (by omega))
    rw [Nat.pow_succ, Nat.mul_comm (a^d), Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left a ih)
    rw [Nat.mul_add]
    have := Nat.mul_le_mul_right z pos
    omega

end
end LinearMatroid.OrderedRowDefect
