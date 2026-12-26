import LinearMatroid.SharedSample
import LinearMatroid.SampleCut

/-! The shared row cut of ROBUST_CELLS.md. Inside one column use the
minor on X ∪ Y with basis Y. Lists are expensive first. -/
namespace LinearMatroid.RobustCells
open Classical LocalOrder SharedSample SampleCut
noncomputable section
variable {α β : Type}

def blue (row : α → β) (R : Mask β) : Mask α := fun x => ¬ R (row x)

-- Only red challengers and blue insiders are live.
def liveMask (B : Mask α) (row : α → β) (R : Mask β) : Mask α :=
  fun y => (B y ∧ ¬ R (row y)) ∨ (¬ B y ∧ R (row y))

def score (M : Rank α) (B : Mask α) (row : α → β) (R : Mask β) (xs : List α) :=
  tally (fun x t => ¬ B x ∧ R (row x) ∧
    pick M (frozen B (blue row R)) (liveMask B row R)
      x t) xs

theorem fair (M : Rank α) (B : Mask α) (row : α → β) (R : Mask β)
    (x : α) (t : List α)
    (sep : ¬ B x → ∀ y, B y → row y = row x → y ∈ t) :
    outsider M B (blue row (SampleCut.flip (row x) R)) x t =
    outsider M B (blue row R) x t := by
  by_cases b : B x
  · simp [outsider,b]
  have pools : pool (frozen B (blue row (SampleCut.flip (row x) R)))
      (active B (blue row (SampleCut.flip (row x) R))) t =
      pool (frozen B (blue row R)) (active B (blue row R)) t := by
    funext y
    have := sep b y
    simp only [pool,active,frozen,seen,blue,SampleCut.flip]
    split <;> grind
  simp [outsider,pick,pools,active,frozen,b]

private theorem leMass (cs : List β) (f g : Mask β → Nat) (h : ∀ R, f R ≤ g R) :
    mass cs f ≤ mass cs g := by
  induction cs generalizing f g with
  | nil => exact h _
  | cons c cs ih =>
    simp only [mass]
    exact Nat.add_le_add (ih f g h) (ih _ _ (fun R => h _))

private theorem sample (cs : List β) (c : β) (mem : c ∈ cs)
    (f : Mask β → Prop) (same : ∀ R, f (SampleCut.flip c R) = f R) :
    mass cs (fun R => if f R then 1 else 0) =
      2 * mass cs (fun R => if R c ∧ f R then 1 else 0) := by
  let g := fun R : Mask β => if R c ∧ f R then 1 else 0
  have e : (fun R => if f R then 1 else 0) = (fun R => g R + g (SampleCut.flip c R)) := by
    funext R
    simp only [g,same]
    by_cases h : R c <;> simp [SampleCut.flip,h]
  rw [e,linear,symmetry cs c mem g,Nat.two_mul]

def Sep (B : Mask α) (row : α → β) (xs : List α) :=
  ∀ x t, (∃ l, xs = l ++ x::t) → ¬ B x → ∀ y, B y → row y = row x → y ∈ t

theorem half (M : Rank α) (B : Mask α) (row : α → β)
    (cs : List β) (full : ∀ c, c ∈ cs) (xs : List α) (sep : Sep B row xs) :
    mass cs (fun R => tally (outsider M B (blue row R)) xs) ≤
      2 * mass cs (fun R => score M B row R xs) := by
  induction xs with
  | nil =>
    have z : mass cs (fun _ => 0) = 0 := by clear full; induction cs <;> simp_all [mass]
    simp [tally,score,z]
  | cons x t ih =>
    have h := ih (fun y s ⟨l,e⟩ => sep y s ⟨x::l,by simp [e]⟩)
    have a := sample cs (row x) (full _) (fun R => outsider M B (blue row R) x t)
      (fun R => fair M B row R x t (sep x t ⟨[],rfl⟩))
    have b := leMass cs (fun R => if R (row x) ∧ outsider M B (blue row R) x t then 1 else 0)
      (fun R => (fun v : Prop => if v then 1 else 0) (¬ B x ∧ R (row x) ∧
        pick M (frozen B (blue row R)) (liveMask B row R) x t)) (by
          intro R
          split
          next w =>
            have inc : pick M (frozen B (blue row R)) (liveMask B row R) x t := by
              refine ⟨Or.inr ⟨w.2.1,w.1⟩,Rank.smaller ?_ w.2.2.2⟩
              intro y hy
              simp only [pool,active,frozen,blue,seen,liveMask] at hy ⊢
              grind
            simp [w.2.1,w.1,inc]
          next => omega)
    simp only [score,tally,linear] at h ⊢
    rw [Nat.mul_add, a]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ b) h

theorem quarter (M : Rank α) (B : Mask α) (row : α → β)
    (cs : List β) (full : ∀ c, c ∈ cs) (xs : List α) (sep : Sep B row xs)
    (ground : ∀ x, x ∈ xs)
    (basis : ∀ R, M.r (frozen B (blue row R)) +
      sizeOfMask (fun y => B y ∧ blue row R y) xs = M.r allItems) :
    mass cs (fun _ => tally (fun x t => B x ∧ ¬ takeItem M allItems x t) xs) ≤
      4 * mass cs (fun R => score M B row R xs) := by
  let lose := fun x t => B x ∧ ¬ takeItem M allItems x t
  let pay := fun R x t => B x ∧ blue row R x ∧ ¬ takeItem M allItems x t
  have fairLoss (ys : List α) :
      mass cs (fun _ => tally lose ys) = 2 * mass cs (fun R => tally (pay R) ys) := by
    induction ys with
    | nil =>
      have z : mass cs (fun _ => 0) = 0 := by
        clear full
        induction cs with
        | nil => rfl
        | cons c cs ih => simp [mass,ih]
      simp [tally,z]
    | cons x t ih =>
      have h := sample cs (row x) (full _) (fun _ => lose x t) (fun _ => rfl)
      let g := fun R : Mask β => if R (row x) ∧ lose x t then 1 else 0
      have e : (fun R => (fun v : Prop => if v then 1 else 0) (pay R x t)) =
          (fun R => g (SampleCut.flip (row x) R)) := by
        funext R
        simp [g,pay,blue,lose,SampleCut.flip,and_left_comm]
        split <;> grind
      simp only [tally,linear]
      rw [Nat.mul_add,ih,e,symmetry cs _ (full _) g]
      apply congrArg (fun n => n + 2 * mass cs (fun R => tally (pay R) t))
      rw [h]
      congr 2
      funext R
      unfold g
      split <;> grind
  have l := leMass cs (fun R => tally (pay R) xs)
    (fun R => tally (outsider M B (blue row R)) xs)
    (fun R => SharedSample.rows M B (blue row R) xs ground (basis R))
  have h := half M B row cs full xs sep
  change mass cs (fun _ => tally lose xs) ≤ _
  rw [fairLoss]
  omega

/-- The two expectation bounds after summing over columns. -/
theorem deficiency (r g h x y d scale twiceMass : Nat)
    (pos : 0 < scale)
    (loss : x + y ≤ r + d)
    (decouple : scale*d ≤ 2 * twiceMass)
    (span : twiceMass ≤ scale*(g+h)) :
    x + y + g + h ≤ r + 3*(g+h) := by
  have a : d ≤ 2*(g+h) := Nat.le_of_mul_le_mul_left (by rw [Nat.mul_left_comm scale 2]; omega) pos
  omega

end
end LinearMatroid.RobustCells
