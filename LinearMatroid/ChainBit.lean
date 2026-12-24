import Std

/-! One target between two chains. Indices of paths start at zero. -/
namespace LinearMatroid.ChainBit

def a (i k : Nat) : Int := 8 * (i : Int) + 2 - 4 * (k : Int)
def b (i k : Nat) : Int := 4 * (k : Int) - 8 * (i : Int) - 5

def lost (m : Nat) (A B : Nat → Prop) := ∃ i < m, A i ∧ B i

theorem odd (m i : Nat) (h : i < m) :
    a i (2*i+1) < 0 ∧ b i (2*i+1) < 0 ∧
    ∀ A B, A i → B i → lost m A B := by
  unfold a b
  exact ⟨by omega,by omega,fun _ _ u v => ⟨i,h,u,v⟩⟩

theorem even (m j : Nat) :
    0 < a j (2*j) ∧ (0 < j → 0 < b (j-1) (2*j)) ∧
    ∀ A B : Nat → Prop, (∀ i k, i ≤ k → A k → A i) →
      (∀ i k, i ≤ k → B i → B k) →
      (j < m → ¬ A j) → (0 < j → ¬ B (j-1)) → ¬ lost m A B := by
  unfold a b
  refine ⟨by omega,by omega,?_⟩
  rintro A B ha hb u v ⟨i,h,t,s⟩
  by_cases e : j ≤ i
  · exact u (by omega) (ha j i e t)
  · exact v (by omega) (hb i (j-1) (by omega) s)

theorem alternates (m k : Nat) (h : k ≤ 2*m) :
    lost m (fun i => a i k < 0) (fun i => b i k < 0) ↔ k % 2 = 1 := by
  unfold lost a b
  constructor
  · rintro ⟨i,_,u,v⟩
    omega
  · intro w
    exact ⟨k/2,by omega,by omega,by omega⟩

/-- A fixed affine comparison holds on an interval of shifts. -/
theorem interval (s t : Int) (i j k : Nat) (u : i ≤ j) (v : j ≤ k)
    (l : s * i ≤ t) (r : s * k ≤ t) : s * j ≤ t := by
  by_cases h : 0 ≤ s
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) h) r
  · exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) (by omega)) l

/-- A round partitions a consecutive input interval into at most r
consecutive pieces. Empty pieces are allowed. -/
def Solves (r : Nat) : Nat → Nat → Nat → Prop
  | 0, lo, len => ∀ i < len, (lo+i)%2 = lo%2
  | q+1, _, len => ∃ parts : List Nat, parts.length ≤ r ∧ len = parts.sum ∧
      ∀ s ∈ parts, ∃ start, Solves r q start s

theorem depth {r q lo len : Nat} (s : Solves r q lo len) : len ≤ r^q := by
  induction q generalizing lo len with
  | zero =>
    rw [Solves] at s
    simp only [Nat.pow_zero]
    by_cases h : 1 < len
    · have := s 1 h
      omega
    omega
  | succ q ih =>
    rw [Solves] at s
    obtain ⟨parts,few,rfl,child⟩ := s
    have bound (xs : List Nat) (small : ∀ i ∈ xs, i ≤ r^q) :
        xs.sum ≤ xs.length * r^q := by
      induction xs with
      | nil => simp
      | cons i xs step =>
        have t := step fun j h => small j (.tail _ h)
        have u := small i (.head _)
        simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
    rw [Nat.pow_succ,Nat.mul_comm]
    apply Nat.le_trans (bound parts ?_) (Nat.mul_le_mul_right _ few)
    intro i hi
    obtain ⟨_,h⟩ := child i hi
    exact ih h

end LinearMatroid.ChainBit
