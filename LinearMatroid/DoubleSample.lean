import LinearMatroid.Repair

/-! Sampling both sides of a family of matroid requests. -/
namespace LinearMatroid.DoubleSample
open Classical Repair
noncomputable section

/-- Unnormalised moments over an adaptive scan. One of c+1 branches
selects the key. A flagged key spends one unit only if selected. -/
inductive Scan (c : Nat) : Nat → Nat → Nat → Nat → Prop
  | done (r) : Scan c 0 r 0 0
  | skip {d r x y u v} : Scan c d r x y → Scan c d r u v →
      Scan c (d+1) r (x+c*u) (y+c*v)
  | flag {d r x y u v} : Scan c d r x y → Scan c d (r+1) u v →
      Scan c (d+1) (r+1) ((c+1)^(d+1)+x+c*u) ((c+1)^(d+1)+2*(x+c*u)+y+c*v)

def sq (c r : Nat) := (c+1)^2*r*r + c*(c+1)*r

theorem moments {c d r x y : Nat} (s : Scan c d r x y) :
    x ≤ (c+1)^d*((c+1)*r) ∧ y ≤ (c+1)^d*sq c r := by
  induction s with
  | done => simp
  | @skip d r x y u v a b ih jh =>
    have := Nat.mul_le_mul_left c jh.1
    have := Nat.mul_le_mul_left c jh.2
    rw [Nat.pow_succ]
    constructor <;> grind
  | @flag d r x y u v a b ih jh =>
    have := Nat.mul_le_mul_left c jh.1
    have := Nat.mul_le_mul_left c jh.2
    unfold sq at *
    rw [Nat.pow_succ]
    constructor <;> grind

variable {α : Type}

/-- The new flags are greedy increments of a monotone difference
of ranks. No submodularity of that difference is needed. -/
def run (c : Nat) (f : Mask α → Nat) : List α → Mask α → Nat × Nat
  | [], _ => (0,0)
  | x::xs, S =>
    let (a,b) := run c f xs (add x S)
    let (u,v) := run c f xs S
    if f S < f (add x S) then
      ((c+1)^(xs.length+1)+a+c*u, (c+1)^(xs.length+1)+2*(a+c*u)+b+c*v)
    else (a+c*u,b+c*v)

theorem valid (c R : Nat) (f : Mask α → Nat) (cap : ∀ A, f A ≤ R)
    (step : ∀ x A, f A ≤ f (add x A) ∧ f (add x A) ≤ f A + 1)
    (xs : List α) (S : Mask α) :
    Scan c xs.length (R-f S) (run c f xs S).1 (run c f xs S).2 := by
  induction xs generalizing S with
  | nil => exact .done _
  | cons x xs ih =>
    have a := ih (add x S)
    have b := ih S
    have := step x S
    have := cap (add x S)
    simp only [run,List.length_cons]
    by_cases h : f S < f (add x S)
    · rw [show R-f S = R-f (add x S)+1 by omega] at b ⊢
      simp only [h]
      exact .flag a b
    · rw [show f (add x S) = f S by omega] at a
      simp only [h]
      exact .skip a b

/-- A sampled row may pay for several misses at once. -/
theorem insertTotal (c : Nat) (xs : List α) (nd : xs.Nodup)
    (bill : Mask α → α → Nat) (ys : List α) (sub : ys ⊆ xs) :
    massD c xs (fun S => (ys.map fun i => bill (add i S) i).sum) =
      (c+1) * massD c xs (fun S => (ys.map fun i => if S i then bill S i else 0).sum) := by
  induction ys with
  | nil =>
    have z := plus c xs (fun _ => 0) (fun _ => 0)
    simp only [Nat.add_zero] at z
    simp [show massD c xs (fun _ => 0) = 0 by omega]
  | cons i ys ih =>
    have e := coin c xs nd i (sub (by simp)) (fun S => bill (add i S) i)
      (fun S => by rw [show add i (add i S) = add i S by funext y; simp [add]])
    have eq (S : Mask α) :
        (if S i then bill (add i S) i else 0) = (if S i then bill S i else 0) := by
      by_cases h : S i
      · rw [show add i S = S by funext y; simp [add]; grind]
      · simp [h]
    simp only [eq] at e
    have t := ih (fun y hy => sub (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,plus,Nat.mul_add] at t ⊢
    rw [e,t]

/-- Fix the sampled keys. Bill each enlarged row its number of
allocated sampled blockers. The sampled bills together fit in budget. -/
theorem misses (c : Nat) (xs : List α) (nd : xs.Nodup)
    (bill : Mask α → α → Nat) (lost : Mask α → Nat) (budget : Nat)
    (split : ∀ S, lost S ≤ (xs.map fun i => bill (add i S) i).sum)
    (charge : ∀ S, (xs.map fun i => if S i then bill S i else 0).sum ≤ budget) :
    massD c xs lost ≤ (c+1) * massD c xs (fun _ => budget) := by
  have h := mono c xs lost _ split
  rw [insertTotal c xs nd bill xs (fun _ hx => hx)] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (mono c xs _ _ charge))

/-- Direct row greedy beats the clean prefix count at the first
discrepancy. The extra rank must be paid by a blocker in that row. -/
theorem spill (old augmented assigned clean actual blockers : Nat)
    (join : old + actual ≤ augmented)
    (decompose : augmented ≤ old + assigned)
    (available : assigned ≤ clean + blockers)
    (improve : clean < actual) : 0 < blockers := by omega

end
end LinearMatroid.DoubleSample
