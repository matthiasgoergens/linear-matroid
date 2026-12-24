import LinearMatroid.InversionMatch
import LinearMatroid.MaskRefine

/-! Finite independent price replacement and integer offset calibration. -/
namespace LinearMatroid.MaskPrices
open Classical InversionMatch
noncomputable section

variable {α : Type}

/-- When a mask moves up, old winners in it persist. -/
theorem rise (M : Rank α) (p q : Order α) (A : Mask α)
    (up : ∀ x, A x → ∀ y, q.pos y < q.pos x → p.pos y < p.pos x)
    (x : α) (a : A x) (w : win M p x) : win M q x :=
  Rank.smaller (up x a) w

def card (xs : List α) (A : Mask α) : Nat :=
  (xs.filter fun x => decide (A x)).length

theorem transfer (xs : List α) (P Q A : Mask α)
    (stay : ∀ x, A x → P x → Q x)
    (outside : ∀ x, ¬A x → Q x → P x) :
    card xs (fun x => Q x ∧ ¬P x) + card xs (fun x => P x ∧ A x) =
      card xs (fun x => Q x ∧ A x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := stay x
    have := outside x
    simp only [card,List.filter_cons] at *
    split <;> split <;> split <;> grind

/-- The upper and lower one-step estimates for a lattice minimiser.
The perturbation cost outside of score ties is exactly linear.
All counts are scaled to clear denominators. -/
theorem calibrate (p q err plus minus : Int)
    (minPlus : 0 ≤ plus) (minMinus : 0 ≤ minus)
    (up : plus ≤ q-p+err) (down : minus ≤ p-q+err) :
    q ≤ p+err ∧ p ≤ q+err := by omega

/-- Two independent copies of every coordinate. At a hybrid, the
counted score depends only on the first copy of each pair. -/
abbrev Tape (ι : Type) := ι → Nat × Nat

variable {ι : Type}

def flip (i : ι) (s : Tape ι) : Tape ι :=
  fun j => if i = j then (s j).swap else s j

def walk (bits : List ι) (s : Tape ι) := bits.foldl (fun t i => flip i t) s

theorem endpoint (bits : List ι) (nd : bits.Nodup) (s : Tape ι) (i : ι) :
    walk bits s i = if i ∈ bits then (s i).swap else s i := by
  induction bits generalizing s with
  | nil => simp [walk]
  | cons a t ih =>
    have h := List.nodup_cons.mp nd
    change walk t (flip a s) i = _
    rw [ih h.2]
    by_cases e : a = i
    · subst a; simp [h.1,flip]
    · simp [flip,e,Ne.symm e]

def mass (xs : List (Tape ι)) (f : Tape ι → Nat) := (xs.map f).sum

theorem sumLe (xs : List (Tape ι)) (f g h : Tape ι → Nat)
    (le : ∀ s, f s ≤ g s + h s) :
    mass xs f ≤ mass xs g + mass xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons s xs ih =>
    have := le s
    simp only [mass,List.map_cons,List.sum_cons] at *
    omega

/-- Replacing each coordinate once costs at most twice the total
expected slack. Flip invariance holds for the uniform product of
pairs. No independence is required between successive hybrids. -/
theorem replace (xs : List (Tape ι)) (bits : List ι)
    (dist : Tape ι → Tape ι → Nat) (cost : ι → Tape ι → Nat)
    (self : ∀ s, dist s s = 0)
    (tri : ∀ s t u, dist s u ≤ dist s t + dist t u)
    (move : ∀ i s, dist s (flip i s) ≤ cost i s + cost i (flip i s))
    (inv : ∀ i f, mass xs (fun s => f (flip i s)) = mass xs f) :
    mass xs (fun s => dist s (walk bits s)) ≤
      2 * (bits.map fun i => mass xs (cost i)).sum := by
  induction bits with
  | nil =>
    simp only [walk,List.foldl_nil,self,List.map_nil,List.sum_nil,Nat.mul_zero]
    clear inv
    induction xs <;> simp_all [mass]
  | cons i t ih =>
    have a := sumLe xs _ _ _ (move i)
    rw [inv i (cost i)] at a
    have b := sumLe xs _ _ _ (fun s => tri s (flip i s) (walk t (flip i s)))
    rw [inv i (fun s => dist s (walk t s))] at b
    change mass xs (fun s => dist s (walk t (flip i s))) ≤ _
    rw [List.map_cons,List.sum_cons]
    omega

/-- At fixed total marginal mass, combining two fractional entries
toward the ends never increases the sum of their variances. -/
theorem combine (p q : Rat) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (p1 : p ≤ 1) (q1 : q ≤ 1) :
    Posterior.var (if p+q ≤ 1 then p+q else p+q-1) ≤
      Posterior.var p + Posterior.var q := by
  have := Rat.mul_nonneg p0 q0
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ 1-q by grind)
  unfold Posterior.var
  split <;> grind

/-- For one cell the late winners are included in the prediction,
which cannot be larger than the early answer at a locally maximal
cut. Both the truth and the prediction contain the late winners.
Here union is the size of the union of truth and prediction. -/
theorem exactCell (late early pred truth union : Nat)
    (fit : pred ≤ early) (upper : truth ≤ early)
    (shared : union + late ≤ pred + truth)
    (u : pred ≤ union) (v : truth ≤ union) (same : early = late) :
    union = pred ∧ union = truth := by omega

/-- Only cells with different endpoint counts can contribute to the
errors before undoing the layer move. -/
theorem partialBound (b bad saving moved err : Nat) (cells : bad ≤ 12*saving)
    (estimate : err ≤ b*bad + 2*moved) :
    err ≤ 12*b*saving + 2*moved := by
  have := Nat.mul_le_mul_left b cells
  grind

/-- Select the more frequent predicted polarity and remove dependent
guesses. Inputs can also be expected counts with a common denominator. -/
theorem progress (n d b saving moved small guesses err kept : Nat)
    (size : n ≤ d*small) (many : small ≤ 2*guesses)
    (mistakes : err ≤ 12*b*saving + 2*moved)
    (trim : guesses ≤ kept + err)
    (few : 384*d*(12*b*saving + 2*moved) ≤ n) :
    n + 4*d*95*err ≤ 4*d*kept := by
  have := Nat.mul_le_mul_left (384*d) mistakes
  have := Nat.mul_le_mul_left d many
  have := Nat.mul_le_mul_left (4*d) trim
  grind

end
end LinearMatroid.MaskPrices

namespace LinearMatroid.MaskPrices

/-- Both scans include the last-position answer and lie inside the
first-position answer. The union minus intersection is their bit cost. -/
theorem width (first last union inter : Nat)
    (u : union ≤ first) (i : last ≤ inter) :
    union - inter ≤ first - last := by omega

/-- (width, errors) per queried cell. Charge a threshold only to
nonzero errors, then add every excess above the threshold. -/
theorem capped (xs : List (Nat × Nat)) (t : Nat)
    (ok : ∀ x ∈ xs, x.2 ≤ x.1) :
    (xs.map Prod.snd).sum ≤
      t * (xs.filter fun x => x.2 != 0).length +
      (xs.map fun x => x.1 - t).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := ok a (by simp)
    have k := ih (fun x hx => ok x (by simp [hx]))
    by_cases z : a.2 = 0
    · simp [z]
      omega
    · simp [z, Nat.mul_add]
      omega

end LinearMatroid.MaskPrices
