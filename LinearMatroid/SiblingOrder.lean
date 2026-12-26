import Std

/-! Sibling order, incidence charges, and factorial loss in SIBLING_ORDER.md. -/
namespace LinearMatroid.SiblingOrder

/-- For every active child pick one local forward pair. The first
positions of their winners determine the entire sibling suborder. -/
theorem forced {I : Type} (win lose rank : I → Nat)
    (pair : ∀ i, win i < lose i)
    (sound : ∀ i j, win i < lose j → rank i ≤ rank j)
    (inj : ∀ i j, rank i = rank j → i = j)
    (i j : I) : win i < win j ↔ rank i < rank j := by
  constructor
  · intro h
    have le := sound i j (Nat.lt_trans h (pair j))
    apply Nat.lt_of_le_of_ne le
    intro eq
    have := inj i j eq
    subst j
    omega
  · intro h
    have := pair i
    by_cases q : win j < lose i
    · have := sound j i q
      omega
    · omega

/-- The booleans in a list are the active-child indicators at
dense nodes with a possible pair to this loser. All nodes with
a subsequent incidence have an active child. -/
def covered : List Bool → Prop
  | [] => True
  | b :: bs => (bs ≠ [] → b = true) ∧ covered bs

theorem deepest (bs : List Bool) (h : covered bs) :
    bs.length ≤ 1 + bs.count true := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [covered] at h
    by_cases empty : bs = []
    · subst bs
      simp
    · rw [h.1 empty]
      have := ih h.2
      simp
      omega

/-- A good node with t = R*u leaves and k active children. -/
theorem extra (h R u k : Nat) (small : k * h^4 ≤ R) :
    h^3 * (k * (h*u)) ≤ R*u := by
  calc
    _ = k * h^4 * u := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right u small

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

theorem factMono {n m : Nat} (h : n ≤ m) : fact n ≤ fact m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [fact]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem tail (b i : Nat) : b^i ≤ fact (b+i) := by
  induction i with
  | zero =>
    rw [Nat.pow_zero]
    exact factMono (Nat.zero_le _)
  | succ i ih =>
    rw [Nat.pow_succ, ← Nat.add_assoc, fact]
    exact Nat.mul_le_mul ih (by omega)

def block (h u : Nat) := 2^(2*h^6*u)
def fan (h u : Nat) := (block h u + block h u)*h^4

/-- One bad node costs at least h² t bits in the random sibling order. -/
theorem rare (h u k : Nat) (bad : fan h u < k*h^4) :
    2^(h^2 * (fan h u * u)) ≤ fact k := by
  have size : block h u + block h u ≤ k := by
    unfold fan at bad
    by_cases w : k ≤ block h u + block h u
    · exact False.elim (Nat.not_le_of_lt bad (Nat.mul_le_mul_right _ w))
    · omega
  have power : h^2 * (fan h u * u) = (2*h^6*u) * block h u := by
    unfold fan
    rw [← Nat.two_mul]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  rw [power,Nat.pow_mul]
  exact Nat.le_trans (tail (block h u) (block h u)) (factMono size)

end LinearMatroid.SiblingOrder
