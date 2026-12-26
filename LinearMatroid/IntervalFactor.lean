import Std

/-! Recursive binary factorisation for INTERVAL_FACTOR.md. Coordinates
double each round. The two types of allowed support are disjoint Q
intervals in forward order, and overlapping intervals in P order. -/
namespace LinearMatroid.IntervalFactor

def Vec : Nat → Type
  | 0 => Bool
  | n+1 => Vec n × Vec n

def Axis : Nat → Type
  | 0 => Unit
  | n+1 => Sum (Axis n) (Axis n)

def Idx : Nat → Type
  | 0 => Unit
  | n+1 => Sum (Idx n) (Sum (Idx n) (Axis n))

def zero : (n : Nat) → Vec n
  | 0 => false
  | n+1 => (zero n, zero n)

def dot : (n : Nat) → Vec n → Vec n → Bool
  | 0, a, b => a && b
  | n+1, (a,b), (c,d) => dot n a c ^^ dot n b d

def unit : (n : Nat) → Axis n → Vec n
  | 0, _ => true
  | n+1, .inl i => (unit n i, zero n)
  | n+1, .inr i => (zero n, unit n i)

def row : (n : Nat) → Idx n → Vec n
  | 0, _ => true
  | n+1, .inl i => (row n i, zero n)
  | n+1, .inr (.inl i) => (zero n, row n i)
  | n+1, .inr (.inr i) => (unit n i, unit n i)

def col : (n : Nat) → Idx n → Vec n
  | 0, _ => true
  | n+1, .inl i => (col n i, zero n)
  | n+1, .inr (.inl i) => (col n i, col n i)
  | n+1, .inr (.inr i) => (zero n, unit n i)

def entry (n : Nat) (i j : Idx n) := dot n (row n i) (col n j)

@[simp] theorem zeros (n : Nat) (x : Vec n) :
    dot n (zero n) x = false ∧ dot n x (zero n) = false := by
  induction n with
  | zero => cases x <;> decide
  | succ n ih =>
    obtain ⟨a,b⟩ := x
    simp [dot,zero,ih]

theorem axes (n : Nat) (i j : Axis n) :
    dot n (unit n i) (unit n j) = true ↔ i = j := by
  induction n with
  | zero => cases i; cases j; exact iff_of_true rfl rfl
  | succ n ih => change Sum (Axis n) (Axis n) at i j; cases i <;> cases j <;> simp [unit,dot,zeros,ih] <;> exact ⟨fun h => by rw [h], fun h => by cases h; rfl⟩

/-- P places the right copy before the new indices before the left copy.
Q starts all new intervals before the copies and ends them after both. -/
def C : (n : Nat) → Idx n → Idx n → Prop
  | 0, _, _ => True
  | n+1, .inl i, .inl j => C n i j
  | _+1, .inl _, .inr (.inl _) => True
  | n+1, .inr (.inl i), .inr (.inl j) => C n i j
  | _+1, .inr (.inr i), .inr (.inr j) => i = j
  | _+1, _, _ => False

def D : (n : Nat) → Idx n → Idx n → Prop
  | 0, _, _ => False
  | n+1, .inl i, .inl j => D n i j
  | n+1, .inr (.inl i), .inr (.inl j) => D n i j
  | _+1, .inr (.inl _), .inr (.inr _) => True
  | _+1, .inr (.inr _), .inl _ => True
  | _+1, _, _ => False

theorem diagonal (n : Nat) (i : Idx n) : entry n i i = true ∧ C n i i ∧ ¬ D n i i := by
  induction n with
  | zero => simp [entry,dot,row,col,C,D]
  | succ n ih =>
    rcases i with i|i|i <;> simp [entry,C,D,dot,row,col,zeros,axes] <;>
      simpa [entry] using ih i

theorem support (n : Nat) (i j : Idx n) :
    entry n i j = true → C n i j ∨ D n i j := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rcases i with i|i|i <;> rcases j with j|j|j <;>
      simp [entry,C,D,dot,row,col,zeros,axes] <;> simpa [entry] using ih i j

def size : Nat → Nat
  | 0 => 1
  | n+1 => 2 * size n + 2^n

theorem count (n : Nat) : 2 * size n = (n+2)*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [size,Nat.pow_succ,ih,show n+1+2 = (n+2)+1 by omega,Nat.add_mul (n+2) 1,Nat.one_mul,
      ← Nat.mul_assoc (n+2)]
    omega

end LinearMatroid.IntervalFactor
