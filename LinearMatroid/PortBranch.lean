import LinearMatroid.PortTree

namespace LinearMatroid.PortBranch

/-- x is the incoming bit, p the outgoing bit. The residual a is
the marginal above its minimum at fixed p. -/
def down (k a : Int) (x p : Bool) : Int :=
  (if x then 0 else a) - (if p then k else 0)

/-- Here a is the shortfall from the maximum at fixed p. -/
def up (k a : Int) (x p : Bool) : Int :=
  (if x then a else 0) + (if p then k else 0)

theorem downStep (k a b : Int) (x y p q : Bool)
    (ha : 0 ≤ a ∧ a ≤ k) (hb : 0 ≤ b ∧ b ≤ k)
    (hx : x = true → y = true) (hp : p = true → q = true)
    (dr : p = q → b ≤ a) :
    -k ≤ down k b y q ∧ down k b y q ≤ down k a x p ∧ down k a x p ≤ k := by
  cases x <;> cases y <;> cases p <;> cases q <;> simp_all [down] <;> omega

theorem upStep (k a b : Int) (x y p q : Bool)
    (ha : 0 ≤ a ∧ a ≤ k) (hb : 0 ≤ b ∧ b ≤ k)
    (hx : x = true → y = true) (hp : p = true → q = true)
    (dr : p = q → a ≤ b) :
    0 ≤ up k a x p ∧ up k a x p ≤ up k b y q ∧ up k b y q ≤ 2*k := by
  cases x <;> cases y <;> cases p <;> cases q <;> simp_all [up] <;> omega

/-- Project out all bits. Take a minimising f₁ and b minimising g₀.
Only the two cross tests at meet and join are needed. -/
theorem project {α : Type} (f₀ f₁ g₀ g₁ : (α → Prop) → Int)
    (a b : α → Prop) (lo hi : Int)
    (sub : f₀ (fun i => a i ∧ b i) + f₁ (fun i => a i ∨ b i) ≤ f₀ b + f₁ a)
    (before : ∀ z, lo ≤ f₀ z)
    (after : ∀ z, hi ≤ g₁ z)
    (dec : ∀ u v, TableProbes.Le u v → g₁ v - f₁ v ≤ g₀ u - f₀ u) :
    hi - g₀ b ≤ f₁ a - lo := by
  have h := dec b (fun i => a i ∨ b i) (fun _ => Or.inr)
  have := before (fun i => a i ∧ b i)
  have h' := after (fun i => a i ∨ b i)
  omega

/-- The two normalised ranks differ by at most four budgets. -/
theorem residual (l₀ l₁ u₀ u₁ f₀ f₁ k : Int)
    (a : l₀ ≤ f₀+k) (b : f₁-k ≤ l₁)
    (c : f₀ ≤ u₀) (d : u₁ ≤ f₁+2*k) :
    (u₁-u₀)-(l₁-l₀) ≤ 4*k := by omega

/-- Branching count by induction. Add child counts of edges e and
terminal vertices t, then charge all d outgoing edges at a fork. -/
theorem fork (e t d : Nat) (ih : e + 2*d ≤ 2*t) (branch : 2 ≤ d) :
    (e+d) + 2 ≤ 2*t := by omega

theorem shrink (n k e t m : Nat) (pack : 16*k*t ≤ n)
    (edges : e ≤ 2*t) (left : m ≤ 4*k*e) : 2*m ≤ n := by
  have h := Nat.mul_le_mul_left (4*k) edges
  rw [Nat.mul_assoc 4 k (2*t), Nat.mul_left_comm k 2] at h
  rw [Nat.mul_assoc] at pack
  omega

/-- If every induced slot rank avoids the interior interval,
unit steps prevent a transition between the two extremes. -/
theorem narrow (f : Nat → Nat) (m g k : Nat) (size : 2*k+2 ≤ g)
    (step : ∀ i, i < m → f i ≤ f (i+1)+1)
    (avoid : ∀ i, i ≤ m → f i ≤ k ∨ g ≤ f i+k)
    (cap : f 0 ≤ g) : f 0 ≤ f m+k := by
  rcases avoid 0 (by omega) with small | large
  · omega
  suffices g ≤ f m + k by omega
  induction m with
  | zero => exact large
  | succ m ih =>
    have h := ih (fun i hi => step i (by omega)) (fun i hi => avoid i (by omega))
    have := avoid (m+1) (by omega)
    have := step m (by omega)
    omega

end LinearMatroid.PortBranch
