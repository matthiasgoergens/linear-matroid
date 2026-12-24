import LinearMatroid.Cover

/-! A pair witness survives after sampling either endpoint and releasing
at most one more row. L is the set of labels strictly cheaper than x. -/
namespace LinearMatroid.RowStars
variable {α : Type} {M : Rank α} {B S T L : Mask α} {x i j : α}

def before (B S L : Mask α) : Mask α := fun y => (B y ∧ ¬ S y) ∨ L y

def wins (M : Rank α) (B S L : Mask α) (x : α) :=
  ¬ (B x ∧ ¬ S x) ∧ M.r (before B S L) < M.r (add x (before B S L))

theorem liftWin (st : Sub S T) (h : wins M B S L x) : wins M B T L x := by
  refine ⟨fun e => h.1 ⟨e.1,fun s => e.2 (st x s)⟩, Rank.smaller ?_ h.2⟩
  intro y hy
  exact hy.imp_left fun e => ⟨e.1,fun s => e.2 (st y s)⟩

def exposed (M : Rank α) (B S L : Mask α) (x : α) :=
  wins M B S L x ∨ ∃ j, B j ∧ ¬ S j ∧ wins M B (add j S) L x

theorem sound (h : exposed M B S L x) :
    M.r L < M.r (add x L) := by
  rcases h with h | ⟨j,_,_,h⟩ <;> exact Rank.smaller (fun _ e => Or.inr e) h.2

theorem touch (hit : S i) (row : B j)
    (pair : wins M B (fun y => y = i ∨ y = j) L x) : exposed M B S L x := by
  by_cases h : S j
  · exact .inl (liftWin (by intro y e; rcases e with rfl|rfl <;> assumption) pair)
  · refine .inr ⟨j,row,h,liftWin ?_ pair⟩
    intro y e
    rcases e with rfl|rfl
    · exact Or.inr hit
    · exact Or.inl rfl

def miss : List Rat → Rat
  | [] => 1
  | p :: ps => (1-p) * miss ps

theorem productBound (ps : List Rat) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    0 ≤ ps.sum ∧ 0 ≤ miss ps ∧ (1 + ps.sum) * miss ps ≤ 1 := by
  induction ps with
  | nil => simp [miss]; grind
  | cons p ps ih =>
    have ⟨a,b,c⟩ := ih (fun z h => hp z (List.mem_cons_of_mem _ h))
    have ⟨l,u⟩ := hp p (by simp)
    simp only [List.sum_cons, miss]
    refine ⟨by grind, Rat.mul_nonneg (by grind) b, ?_⟩
    have := Rat.mul_nonneg l (show 0 ≤ p + ps.sum by grind)
    have := Rat.mul_le_mul_of_nonneg_right
      (show (1 + (p + ps.sum)) * (1-p) ≤ 1 + ps.sum by grind) b
    grind

/-- Independent sampling with arbitrary rational inclusion probabilities.
Use one entry per distinct incident row. -/
theorem coverage (ps : List Rat) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    min 1 ps.sum ≤ 2 * (1 - miss ps) := by
  have ⟨a,b,c⟩ := productBound ps hp
  by_cases h : ps.sum ≤ 1
  · have : min (1 : Rat) ps.sum ≤ ps.sum := by grind
    by_cases v : miss ps ≤ 1/2
    · grind
    · have := Rat.mul_nonneg a (show 0 ≤ miss ps - 1/2 by grind)
      grind
  · have : min (1 : Rat) ps.sum ≤ 1 := by grind
    have := Rat.mul_nonneg (show 0 ≤ ps.sum - 1 by grind) b
    grind

/-- If a completed experiment is charged at the record rate for its
children and the residual minor, local work pays for the surplus. -/
theorem record {R n C W D : Rat}
    (optimal : R*n ≤ C + R*W + R*(n-D)) :
    R * (D-W) ≤ C := by grind

/-- Scaled form of (4). M is expected truncated endpoint mass and
p is the uniform sampling probability. No division or limit needed. -/
theorem truncated {R n C W D p M t q : Rat}
    (rate : 0 ≤ R)
    (optimal : R*n ≤ C + R*W + R*(n-D))
    (children : W ≤ p*n + 2*t*p*q)
    (covered : p*M ≤ 2*D) :
    R*p*(M - 2*n - 4*t*q) ≤ 2*C := by
  have := record optimal
  have gap : p*(M - 2*n - 4*t*q) ≤ 2*(D-W) := by grind
  have := Rat.mul_le_mul_of_nonneg_left gap rate
  grind

end LinearMatroid.RowStars
