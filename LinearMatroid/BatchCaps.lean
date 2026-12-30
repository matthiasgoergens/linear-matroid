import LinearMatroid.BatchStack

/-! Independent depth limits. The promoted path has a unique marker. -/
namespace LinearMatroid.BatchCaps

def tail : Nat → Rat
  | 0 => 1
  | n+1 => (1 + (1/2 : Rat)^(n+1))/64

def atom (n : Nat) : Rat := tail n - tail (n+1)

theorem half (n : Nat) : 0 ≤ (1/2 : Rat)^n ∧ (1/2 : Rat)^n ≤ 1 := by
  induction n with
  | zero => simp; grind
  | succ i ih => rw [Rat.pow_succ]; grind

theorem bounds (n : Nat) : 1/64 ≤ tail n ∧ tail n ≤ 1 := by
  cases n with
  | zero => simp [tail]; grind
  | succ n => have := half (n+1); simp only [tail]; grind

theorem shrink (n : Nat) : tail (n+1) ≤ 3/128 := by
  have := half n
  simp only [tail, Rat.pow_succ]
  grind

theorem marker (n : Nat) : atom n + atom (n+1) ≤ 251 * atom (n+1) := by
  cases n with
  | zero => simp [atom, tail, Rat.pow_succ]; grind
  | succ n =>
    have := half n
    simp only [atom, tail, Rat.pow_succ]
    grind

def prod (f : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n+1 => prod f n * f n

theorem telescope (n : Nat) :
    prod tail n * tail n * tail (n+1) =
    prod (fun i => tail (i+2)) n * tail 0 * tail 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prod]
    rw [ih]
    grind

theorem prodpos (f : Nat → Rat) (h : ∀ i, 0 ≤ f i) (n : Nat) :
    0 ≤ prod f n := by
  induction n with
  | zero => simp [prod]; grind
  | succ i ih => exact Rat.mul_nonneg ih (h i)

theorem density (n : Nat) :
    (atom n + atom (n+1)) * prod tail n ≤
      32768 * atom (n+1) * prod (fun i => tail (i+2)) n := by
  have p := prodpos tail (fun i => by have := bounds i; grind) n
  have r := prodpos (fun i => tail (i+2)) (fun i => by have := bounds (i+2); grind) n
  have u := bounds n
  have v := bounds (n+1)
  have a := Rat.mul_nonneg (show 0 ≤ tail n - 1/64 by grind)
    (show 0 ≤ tail (n+1) - 1/64 by grind)
  have b := Rat.mul_nonneg p (show 0 ≤ tail n * tail (n+1) - 1/4096 by grind)
  have t := telescope n
  rw [show tail 0 = 1 by rfl, show tail 1 = 3/128 by simp [tail, Rat.pow_succ]; grind] at t
  have z : 0 ≤ atom (n+1) := by
    have := half n
    simp only [atom,tail,Rat.pow_succ]
    grind
  have m := marker n
  have := Rat.mul_nonneg p (show 0 ≤ 251*atom (n+1) - (atom n + atom (n+1)) by grind)
  have := Rat.mul_nonneg z (show 0 ≤ 32768 * prod (fun i => tail (i+2)) n -
    251 * prod tail n by grind)
  grind

def marked (f : Nat → Nat) (j c : Nat) : Prop :=
  c ≤ j ∧ f c = j+1 ∧ ∀ i ≤ j, i ≠ c → j+2 ≤ f i

theorem unique {f : Nat → Nat} {j c b : Nat} (x : marked f j c) (y : marked f j b) :
    c = b := by
  unfold marked at *
  grind

theorem suffix {f : Nat → Nat} {j c a : Nat} (x : marked f j c) (h : c ≤ a) :
    ∀ i, a < i → i ≤ j → i+1 ≤ f i := by
  unfold marked at *
  grind

theorem absorb (here next wins side : Rat)
    (bill : here ≤ 32768*(wins + side))
    (small : side ≤ 2*next/262144) :
    here ≤ 32768*wins + next/4 := by grind

end LinearMatroid.BatchCaps
