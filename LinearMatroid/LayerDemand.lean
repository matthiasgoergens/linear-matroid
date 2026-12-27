import Std

/-! Quantifying excess demand in a hidden layer, with a common
denominator q^n for the sample probabilities. -/
namespace LinearMatroid.LayerDemand

/-- Excess of the most overloaded prefix, built from the tail. -/
def peak : List Nat → Nat
  | [] => 0
  | a::t => a + peak t - 1

theorem prefixBound (a b : List Nat) : a.sum ≤ a.length + peak (a ++ b) := by
  induction a with
  | nil => simp
  | cons x t ih =>
    simp only [List.cons_append, peak, List.length_cons, List.sum_cons]
    omega

/-- If a subset uses only a prefix of slots, its total demand
is bounded by the available slots and the same peak. -/
theorem charge (a b : List Nat) (inside outside slots : Nat)
    (sub : inside ≤ a.sum) (room : a.length ≤ slots) :
    inside + outside ≤ slots + outside + peak (a ++ b) := by
  have := prefixBound a b
  omega

/-- When q = k+1, the head has demand q with probability 1/q,
and zero otherwise. -/
theorem step (k x : Nat) :
    k * ((0+x-1)^2) + ((k+1)+x-1)^2 ≤ (k+1)*(x^2+k) := by
  cases x with
  | zero => simp; grind
  | succ x =>
    rw [show 0+(x+1)-1 = x by omega,show k+1+(x+1)-1 = k+x+1 by omega]
    grind

def mass (k : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, f => f []
  | n+1, f => mass k n (fun xs => k * f (0::xs) + f ((k+1)::xs))

theorem affine (k n : Nat) (f g : List Nat → Nat) (a b : Nat)
    (h : ∀ xs, f xs ≤ a * g xs + b) :
    mass k n f ≤ a * mass k n g + (k+1)^n * b := by
  induction n generalizing f g b with
  | zero => simpa [mass] using h []
  | succ n ih =>
    rw [mass,mass,Nat.pow_succ,Nat.mul_assoc _ (k+1)]
    apply ih
    intro xs
    have := Nat.mul_le_mul_left k (h (0::xs))
    have := h ((k+1)::xs)
    grind

theorem second (k n : Nat) :
    mass k n (fun xs => (peak xs)^2) ≤ (k+1)^n * (n*k) := by
  induction n with
  | zero => simp [mass,peak]
  | succ n ih =>
    rw [mass]
    refine Nat.le_trans (affine k n _ (fun xs => (peak xs)^2) (k+1)
      ((k+1)*k) (fun xs => ?_)) ?_
    · simpa only [peak,Nat.mul_add] using step k (peak xs)
    · have := Nat.mul_le_mul_left (k+1) ih
      rw [Nat.pow_succ]
      grind

/-- The rank minimiser can remove demand only by paying its
capacity. The omitted earlier-layer elements pay one unit each. -/
theorem layer (prev paid omitted wanted covered rest err gain : Nat)
    (formula : prev + gain = paid + omitted + rest)
    (split : wanted = covered + rest)
    (control : prev + covered ≤ paid + omitted + err) :
    wanted ≤ gain + err := by omega

end LinearMatroid.LayerDemand
