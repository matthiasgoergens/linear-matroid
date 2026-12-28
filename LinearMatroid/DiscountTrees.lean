import LinearMatroid.PackedFuture

/-! Integer prices for a traversal that may stop with a nonempty frontier.
Menu entries are sums of child prices. -/
namespace LinearMatroid.DiscountTrees

def units (menu : List Nat) := (menu.map (fun u => 2^u)).sum

def price (menu : List Nat) (k : Nat) := (units menu).log2 - k

theorem kraft (menu : List Nat) (k : Nat) :
    units menu < 2^(price menu k + k + 1) := by
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold price
  omega

theorem valid (menu : List Nat) (k u : Nat) (mem : u ∈ menu) :
    u ≤ price menu k + k := by
  have h : 2^u ≤ units menu := by
    clear k
    induction menu with
    | nil => simp at mem
    | cons x xs ih =>
      change 2^u ≤ 2^x + units xs
      rcases List.mem_cons.mp mem with h | h
      · subst x
        omega
      · have := ih h
        exact Nat.le_add_left_of_le this
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show price menu k + k + 1 ≤ u by omega)
  have := kraft menu k
  omega

/-- Either the stop option pays, or the expanded menu alone does. -/
theorem envelope (menu : List Nat) (k : Nat) :
    2^(price menu k) * 2^k ≤ 2^k + units menu := by
  by_cases h : price menu k = 0
  · simp [h]
  have hp : units menu ≠ 0 := by
    intro eq
    simp [price,eq] at h
  have le := Nat.log2_self_le hp
  rw [← Nat.pow_add, show price menu k + k = (units menu).log2 by
    unfold price at *
    omega]
  exact Nat.le_add_left_of_le le

/-- Starting and ending potentials, total toll, hidden drops, public
loss, exceptional rows and hidden skips (including forced loss). -/
inductive Run (a : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | stop (p : Nat) : Run a p p 0 0 0 0 0
  | step {p rest h u k x f r t e i s z bill : Nat}
      (legal : h ≤ p+k)
      (choice : u + a*e ≤ h + a*(i+s))
      (next : Run a (rest+u) z bill x f r t) :
      Run a (rest+p) z (k+bill) (p+k-h+x) (e+f) (i+r) (s+t)

theorem telescope {a p z k x f r t : Nat} (run : Run a p z k x f r t) :
    z + x + a*f ≤ p + k + a*(r+t) := by
  induction run with
  | stop => simp
  | step legal choice _ ih =>
    simp only [Nat.mul_add] at choice ih ⊢
    omega

theorem accuracy (n c p z k x f r t j : Nat) (hc : 1 ≤ c)
    (run : Run (65536*c) p z k x f r t)
    (budget : p + k ≤ 32*c*n) (small : 256*t ≤ n)
    (patch : j ≤ 2*f)
    (reward : 131072*c*r ≤ 64*c*n + x + c*j) :
    96*f ≤ n := by
  have h := telescope run
  have h1 := Nat.mul_le_mul_left c patch
  have h2 := Nat.mul_le_mul_left c small
  apply Nat.le_of_mul_le_mul_left _ hc
  grind

end LinearMatroid.DiscountTrees

namespace LinearMatroid.DiscountTrees

/-- Restart on pending minors with at most three quarters of the input
size. Each node contributes its local misses before lifting. -/
inductive Epoch : Nat → Nat → Nat → Prop
  | finish (n : Nat) : Epoch n 0 0
  | visit {n m f g v : Nat} (loss : 96*f ≤ n) (shrink : 4*m ≤ 3*n)
      (next : Epoch m g v) : Epoch n (f+g) (n+v)

theorem restart {n f v : Nat} (run : Epoch n f v) :
    24*f ≤ n ∧ v ≤ 4*n := by
  induction run <;> omega

end LinearMatroid.DiscountTrees
