import Std

/-! Min, max and the strict filter, under an ordered coarsening of prices.
Zero is reserved for bottom. -/
namespace LinearMatroid.PriceBuckets

inductive Term where
  | input (i : Nat)
  | lo (a b : Term)
  | hi (a b : Term)
  | keep (a b : Term)

open Term

def price (v : Nat → Nat) : Term → Nat
  | input i => v i
  | lo a b => min (price v a) (price v b)
  | hi a b => max (price v a) (price v b)
  | keep a b => if price v b < price v a then price v a else 0

structure Buckets where
  id : Nat → Nat
  mono : ∀ {a b}, a ≤ b → id a ≤ id b
  zero : id 0 = 0
  small : Nat → Bool
  precise : ∀ {a b}, id a = id b → small (id a) → a = b

/-- An unresolved tie between two operands, using the supplied valuations. -/
def conflict (w : Term → Nat) (small : Nat → Bool) : Term → Prop
  | input _ => False
  | lo a b | hi a b => conflict w small a ∨ conflict w small b
  | keep a b => conflict w small a ∨ conflict w small b ∨
      (w a = w b ∧ small (w a) = false)

theorem filterCorrect (p : Buckets) (a b : Nat)
    (ok : ¬ (p.id a = p.id b ∧ p.small (p.id a) = false)) :
    (if p.id b < p.id a then p.id a else 0) = p.id (if b < a then a else 0) := by
  by_cases h : b < a
  · have lt : p.id b < p.id a := by
      have le := p.mono (Nat.le_of_lt h)
      by_cases same : p.id a = p.id b
      · have eq := p.precise same (by cases e : p.small (p.id a) <;> grind)
        omega
      omega
    simp [h,lt]
  · have := p.mono (show a ≤ b by omega)
    simp [h,Nat.not_lt.mpr this,p.zero]

theorem evaluate (v : Nat → Nat) (p : Buckets) (t : Term) :
    let c := price (p.id ∘ v)
    let r := p.id ∘ price v
    (conflict c p.small t ↔ conflict r p.small t) ∧
      (¬conflict c p.small t → c t = r t) := by
  induction t with
  | input i => simp [conflict,price]
  | lo a b left right | hi a b left right =>
    have ab := p.mono (a := price v a) (b := price v b)
    have ba := p.mono (a := price v b) (b := price v a)
    have mn : p.id (min (price v a) (price v b)) =
        min (p.id (price v a)) (p.id (price v b)) := by
      rw [Nat.min_def]; split <;> omega
    have mx : p.id (max (price v a) (price v b)) =
        max (p.id (price v a)) (p.id (price v b)) := by
      rw [Nat.max_def]; split <;> omega
    simp only [conflict,Function.comp_apply,price] at *
    grind
  | keep a b left right =>
    have f := filterCorrect p (price v a) (price v b)
    simp only [conflict,Function.comp_apply,price] at *
    grind

end LinearMatroid.PriceBuckets
