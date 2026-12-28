import LinearMatroid.SharedPadding
import LinearMatroid.TicketReplay

/-! Exact propagation of a mixed batch into the untouched coordinates. -/
namespace LinearMatroid.BatchSpill
open Classical LocalOrder Freeze Nomination Noisy SharedPadding
noncomputable section
variable {α : Type}

def truth (M : Rank α) := takeItem M allItems
def rest (M : Rank α) (C D : Mask α) := pick M C (allowed C D)
def spill (M : Rank α) (C D : Mask α) :=
  tally (fun x t => allowed C D x ∧ ¬ (truth M x t ↔ rest M C D x t))
def absorbed (M : Rank α) (C D : Mask α) :=
  tally (fun x t => truth M x t ∧ (D x ∨ rest M C D x t) ∧
    ¬pick M C (outside C) x t)
def wrong (M : Rank α) (C D : Mask α) :=
  tally (fun x t => (C x ∧ ¬truth M x t) ∨ (D x ∧ truth M x t))

theorem exactBill (M : Rank α) (C D : Mask α) (apart : ∀ x, C x → ¬D x)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    spill M C D xs + 2*absorbed M C D xs + sizeOfMask C xs + M.r allItems =
      wrong M C D xs + M.r C + M.r (outside D) := by
  have a := total M C (outside C) xs
  rw [pool_full C xs full] at a
  have b := total M C (allowed C D) xs
  rw [show pool C (allowed C D) xs = outside D by
    funext y; have := apart y; simp [pool,allowed,outside,seen,full]; grind] at b
  have cnt (ys : List α) :
      spill M C D ys + 2*absorbed M C D ys + sizeOfMask C ys +
        2*tally (pick M C (outside C)) ys =
      wrong M C D ys + tally (truth M) ys + tally (rest M C D) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have sub (p : pick M C (outside C) x t) : truth M x t := by
        refine ⟨trivial, Rank.smaller ?_ p.2⟩
        intro y hy
        by_cases c : C y
        · exact .inl c
        exact .inr ⟨hy.1,c⟩
      have keep (p : pick M C (outside C) x t) (d : ¬D x) : rest M C D x t :=
        ⟨⟨p.1,d⟩, Rank.smaller (fun _ e => e.imp_right (fun z => ⟨z.1,z.2.1⟩)) p.2⟩
      have live (p : rest M C D x t) : ¬C x ∧ ¬D x := p.1
      have off (p : pick M C (outside C) x t) : ¬C x := p.1
      have := apart x
      simp only [spill,absorbed,wrong,sizeOfMask,tally,allowed] at ih ⊢
      grind
  have g := greedy_rank M allItems xs
  rw [show seen (allItems (α := α)) xs = allItems by funext x; simp [seen,full]] at g
  have := cnt xs
  unfold truth rest at this
  omega

/-- The reported bits P need not agree with the forcing choice C. -/
theorem lift (M : Rank α) (C D P R : Mask α)
    (p : Sub P (join C D)) (r : Sub R (allowed C D)) (xs : List α) :
    dist (join P R) (truth M) xs ≤
      tally (fun x t => join C D x ∧ ¬ (P x ↔ truth M x t)) xs +
        spill M C D xs + dist R (rest M C D) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have hp := p x
    have hr := r x
    simp only [dist,spill,tally,join,allowed] at hp hr ih ⊢
    grind

end

/-- A matching is listed in matched order. Each triple records the target,
the true auxiliary bit and its prediction, after any agreed sign change. -/
def errors (xs : List (Bool × Bool × Bool)) (f g : Bool × Bool × Bool → Bool) :=
  (xs.filter fun v => f v != g v).length

theorem matched (xs : List (Bool × Bool × Bool)) :
    errors xs Prod.fst (·.2.2) ≤
      errors xs Prod.fst (·.2.1) + errors xs (·.2.1) (·.2.2) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := x
    simp only [errors] at *
    cases a <;> cases b <;> cases c <;> simp [List.filter] at * <;> omega

/-- Finite record inequality. Training and encoding are included in the
comparison allowance used for the lower bound. -/
theorem record (n m risk loss child final rate tol : Rat)
    (hard : rate*n-tol ≤ final)
    (decode : final ≤ loss+child)
    (predict : child ≤ rate*m+tol)
    (trained : risk ≤ rate*n+tol) :
    rate*(n-m) ≤ loss+2*tol ∧ risk-loss ≤ rate*m+3*tol := by
  grind

theorem saving (e spillCount nullity conullity absorbedCount removed rate tol : Rat)
    (bill : spillCount+2*absorbedCount+nullity+conullity = e)
    (hard : rate*removed ≤ e+spillCount+tol) :
    rate*removed+nullity+conullity+2*absorbedCount ≤ 2*e+tol := by
  grind

end LinearMatroid.BatchSpill

namespace LinearMatroid.BatchSpill
/-- Pay for either shore of the same rank cut separately. -/
theorem rankBand (n size totalRisk risk rate slack tol : Rat)
    (total : rate*n-tol ≤ totalRisk)
    (left : risk-slack ≤ rate*size+tol)
    (right : totalRisk-risk-slack ≤ rate*(n-size)+tol) :
    risk-rate*size ≤ slack+tol ∧ rate*size-risk ≤ slack+2*tol := by
  grind
end LinearMatroid.BatchSpill
