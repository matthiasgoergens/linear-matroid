import Std

/-! Sampling the targets of a plan, allowing a mask chosen in hindsight. -/
namespace LinearMatroid.HiddenTargets
open Classical
noncomputable section
variable {α β : Type}

/-- Total over all words of k independent draws with replacement. -/
def mass (pool : List α) : Nat → (List α → Nat) → Nat
  | 0,f => f []
  | k+1,f => (pool.map fun x => mass pool k (fun w => f (x::w))).sum

private theorem boundSum (xs : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih => simpa using Nat.add_le_add (h x) ih

private theorem scaleSum (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs <;> simp [*, Nat.mul_add]

theorem scale (pool : List α) (k c : Nat) (f : List α → Nat) :
    mass pool k (fun w => c * f w) = c * mass pool k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [mass, ih, scaleSum]

theorem mono (pool : List α) (k : Nat) (f g : List α → Nat)
    (h : ∀ w, w.length = k → f w ≤ g w) : mass pool k f ≤ mass pool k g := by
  induction k generalizing f g with
  | zero => exact h [] rfl
  | succ k ih =>
    apply boundSum
    intro x
    exact ih _ _ (fun w e => h _ (by simp [e]))

variable (get : List β → α → List β)

/-- Empty bundles indicate spoiled draws. The state records all earlier
bundles, even those the learner ultimately leaves out. -/
def spoiled : List β → List α → Nat
  | _, [] => 0
  | H, x::w => (if get H x = [] then 1 else 0) + spoiled (get H x ++ H) w

theorem moment (pool : List α) (t d : Nat) (k : Nat) (H : List β)
    (cap : ∀ A x, (get A x).length ≤ d)
    (step : ∀ A : List β, A.length < H.length + k*d →
      (pool.map (fun x => t^(if get A x = [] then 1 else 0 : Nat))).sum ≤ 2*pool.length)
    (pos : 0 < d) :
    mass pool k (fun w => t^spoiled get H w) ≤ (2*pool.length)^k := by
  induction k generalizing H with
  | zero => simp [mass,spoiled]
  | succ k ih =>
    rw [mass,Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_left ((2*pool.length)^k) (step H (by
      rw [Nat.succ_mul]; omega)))
    rw [← scaleSum]
    apply boundSum
    intro x
    simp only [spoiled,Nat.pow_add,scale]
    rw [Nat.mul_comm ((2*pool.length)^k)]
    apply Nat.mul_le_mul_left
    apply ih
    intro A ha
    apply step
    have := cap H x
    rw [List.length_append] at ha
    rw [Nat.succ_mul]
    omega

/-- A masked subsequence pays for every fresh bundle it retains. -/
def chosen : List β → List α → List α → List β
  | _, [], _ => []
  | H, x::w, keep =>
    (if x ∈ keep then get H x else []) ++ chosen (get H x ++ H) w keep

theorem coverage (d : Nat) (whole : ∀ H x, get H x = [] ∨ (get H x).length = d)
    (H : List β) (w keep : List α) :
    d * w.countP (fun x => decide (x ∈ keep)) ≤
      (chosen get H w keep).length + d * spoiled get H w := by
  induction w generalizing H with
  | nil => simp
  | cons x w ih =>
    specialize ih (get H x ++ H)
    have := whole H x
    by_cases a : x ∈ keep <;> by_cases b : get H x = [] <;>
      simp [chosen,spoiled,a,b,Nat.mul_add] at * <;> omega

/-- Uniform in the mask, even if chosen after all the draws. -/
theorem rare (pool : List α) (d a k b : Nat) (pos : 0 < d)
    (whole : ∀ H x, get H x = [] ∨ (get H x).length = d)
    (step : ∀ A : List β, A.length < k*d →
      (pool.map (fun x => (2^((b+1)*(2*a)))^(if get A x = [] then 1 else 0 : Nat))).sum ≤ 2*pool.length)
    (event : List α → Prop)
    (witness : ∀ w, w.length = k → event w → ∃ keep : List α,
      k ≤ a * w.countP (fun x => decide (x ∈ keep)) ∧
      2*a*(chosen get [] w keep).length ≤ d*k) :
    2^(b*k) * mass pool k (fun w => if event w then 1 else 0) ≤ pool.length^k := by
  have cap (H x) : (get H x).length ≤ d := by rcases whole H x with e|e <;> simp [e]
  have m := moment get pool (2^((b+1)*(2*a))) d k [] cap (by simpa using step) pos
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a := 2) (n := k) (by decide))
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← scale, ← Nat.mul_pow]
  apply Nat.le_trans _ m
  apply mono
  intro w hw
  split
  next e =>
    obtain ⟨keep, many, small⟩ := witness w hw e
    have v := Nat.mul_le_mul_left (2*a) (coverage get d whole [] w keep)
    have u := Nat.mul_le_mul_left d many
    have r : k ≤ 2*a*spoiled get [] w := by
      apply Nat.le_of_mul_le_mul_left _ pos
      simp only [Nat.mul_add] at v
      grind
    rw [Nat.mul_one,← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.mul_le_mul_left (b+1) r
    grind
  next => simp

end
end LinearMatroid.HiddenTargets
