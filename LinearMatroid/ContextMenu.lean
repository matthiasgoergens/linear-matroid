import Std

/-! Rational arithmetic for learning a plan while keeping its test
distribution uniform. A full binary tree indexes all block cuts. -/
namespace LinearMatroid.ContextMenu

inductive Tree : Nat → Type
  | leaf (q : Rat) : Tree 0
  | fork {h : Nat} (l r : Tree h) : Tree (h+1)

def mean : {h : Nat} → Tree h → Rat
  | _, .leaf q => q
  | _, .fork l r => (mean l + mean r) / 2

def prod : {h : Nat} → Tree h → Rat
  | _, .leaf q => q
  | _, .fork l r => prod l * prod r

def valid : {h : Nat} → Tree h → Prop
  | _, .leaf q => 0 ≤ q
  | _, .fork l r => valid l ∧ valid r

/-- Raise to the number of leaves without taking roots. -/
def power : Nat → Rat → Rat
  | 0, q => q
  | h+1, q => power h q * power h q

theorem mul {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ab : a ≤ b) (cd : c ≤ d) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cd ha)
    (Rat.mul_le_mul_of_nonneg_right ab (Rat.le_trans hc cd))

theorem positive (h : Nat) {q : Rat} (a : 0 ≤ q) : 0 ≤ power h q := by
  induction h with
  | zero => exact a
  | succ h ih => exact Rat.mul_nonneg ih ih

theorem mono (h : Nat) {a b : Rat} (ha : 0 ≤ a) (ab : a ≤ b) :
    power h a ≤ power h b := by
  induction h with
  | zero => exact ab
  | succ h ih => exact mul (positive h ha) (positive h ha) ih ih

theorem distribute (h : Nat) (a b : Rat) :
    power h (a*b) = power h a * power h b := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [power,ih]; grind

theorem pair (x y : Rat) : x*y ≤ ((x+y)/2)*((x+y)/2) := by
  have sq : 0 ≤ (x-y)*(x-y) := by
    by_cases e : 0 ≤ x-y
    · exact Rat.mul_nonneg e e
    · have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y-x by grind)
      grind
  grind

theorem amgm {h : Nat} (s : Tree h) (v : valid s) :
    0 ≤ mean s ∧ 0 ≤ prod s ∧ prod s ≤ power h (mean s) := by
  induction s with
  | leaf q => exact ⟨v,v,Rat.le_refl⟩
  | @fork h l r il ir =>
    obtain ⟨a,b,c⟩ := il v.1
    obtain ⟨d,e,f⟩ := ir v.2
    refine ⟨?_,Rat.mul_nonneg b e,Rat.le_trans (mul b e c f) ?_⟩
    · simp only [mean]; grind
    rw [←distribute, power, mean, ←distribute]
    exact mono h (Rat.mul_nonneg a d) (pair _ _)

/-- Normalise the initial plan weight to one. The cut-wise live
masses have product P. The cap is a rounded-up geometric mean of
the new masses. The ordinary update uses the mean retained fraction. -/
theorem update {h : Nat} (s : Tree h) (v : valid s) (P w cap : Rat)
    (hw : 0 ≤ w) (nonneg : 0 ≤ P) (old : P ≤ power h w)
    (lower : P * prod s ≤ power h cap)
    (upper : power h cap ≤ power h 2 * (P * prod s)) :
    let next := if w * mean s ≤ cap then w * mean s else cap
    next ≤ w * mean s ∧ P * prod s ≤ power h next ∧
      power h next ≤ power h 2 * (P * prod s) := by
  obtain ⟨a,b,c⟩ := amgm s v
  have good := mul nonneg b old c
  rw [←distribute] at good
  dsimp
  by_cases e : w * mean s ≤ cap
  · rw [ite_eq_left e]
    exact ⟨Rat.le_refl,good,Rat.le_trans (mono h (Rat.mul_nonneg hw a) e) upper⟩
  · have lt : cap ≤ w * mean s := by grind
    rw [ite_eq_right e]
    exact ⟨lt,lower,upper⟩

/-- If the loss is 1-Lipschitz and the guessed answer is d exchanges
away, the sampled violation bound pays for the tilt. Take a = 1-p/2
and b = 1/a. The variable m is the mean of 2^(-violations). -/
theorem tilt (a b m : Rat) (ha : 0 ≤ a) (hb : 1 ≤ b) (cancel : b*a = 1)
    (truth guess d : Nat) (lip : truth ≤ guess + d) (moment : m ≤ a^d) :
    b^truth * m ≤ b^guess := by
  have pos : 0 ≤ b := by grind
  have up : b^truth ≤ b^(guess+d) := by
    generalize guess + d = n at lip ⊢
    induction lip with
    | refl => exact Rat.le_refl
    | @step n h ih =>
      rw [Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_left hb (Rat.pow_nonneg (n := n) pos)
      grind
  have e : b^(guess+d) * a^d = b^guess := by
    clear lip moment up
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ a]
      calc
        _ = (b^(guess+d) * a^d) * (b*a) := by grind
        _ = _ := by rw [cancel,ih,Rat.mul_one]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left moment (Rat.pow_nonneg pos))
    (e ▸ Rat.mul_le_mul_of_nonneg_right up (Rat.pow_nonneg ha))

end LinearMatroid.ContextMenu
