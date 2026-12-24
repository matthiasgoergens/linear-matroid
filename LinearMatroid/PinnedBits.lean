import Std

/-! An event in a product of biased bits. Once the free coordinates
are exposed there is at most one successful completion on the rest.
Natural weights avoid division. Reorder the free coordinates first. -/
namespace LinearMatroid.PinnedBits

noncomputable def mass (a b : Nat) : Nat → (List Bool → Prop) → Nat
  | 0, good => by classical exact if good [] then 1 else 0
  | n+1, good => a * mass a b n (fun xs => good (false::xs)) +
                 b * mass a b n (fun xs => good (true::xs))

def pins (free n : Nat) (good : List Bool → Prop) :=
  ∀ x y, x.length = n → y.length = n → good x → good y →
    x.take free = y.take free → x = y

theorem empty (a b n : Nat) (good : List Bool → Prop)
    (none : ∀ x, x.length = n → ¬good x) : mass a b n good = 0 := by
  induction n generalizing good with
  | zero => simp [mass,none [] rfl]
  | succ n ih =>
    rw [mass,ih _ (fun x h => none (false::x) (by simp [h])),
      ih _ (fun x h => none (true::x) (by simp [h]))]
    simp

theorem point {a b : Nat} (ab : b ≤ a) (n : Nat) (good : List Bool → Prop)
    (h : pins 0 n good) : mass a b n good ≤ a^n := by
  induction n generalizing good with
  | zero => simp [mass]; split <;> omega
  | succ n ih =>
    have one (v : Bool) : mass a b n (fun xs => good (v::xs)) ≤ a^n := by
      apply ih
      intro x y hx hy gx gy _
      exact (List.cons.inj (h (v::x) (v::y) (by simp [hx]) (by simp [hy]) gx gy rfl)).2
    rw [mass,Nat.pow_succ, Nat.mul_comm (a^n)]
    by_cases p : ∃ x : List Bool, x.length = n ∧ good (false::x)
    · obtain ⟨x,hx,gx⟩ := p
      have none : ∀ y : List Bool, y.length = n → ¬good (true::y) := by
        intro y hy gy
        have := h (false::x) (true::y) (by simp [hx]) (by simp [hy]) gx gy rfl
        simp at this
      rw [empty _ _ _ _ none, Nat.mul_zero, Nat.add_zero]
      exact Nat.mul_le_mul_left _ (one false)
    · rw [empty _ _ _ _ (fun y hy g => p ⟨y,hy,g⟩),Nat.mul_zero,Nat.zero_add]
      exact Nat.mul_le_mul ab (one true)

theorem productBound {a b : Nat} (ab : b ≤ a) (free forced : Nat)
    (good : List Bool → Prop) (h : pins free (forced+free) good) :
    mass a b (forced+free) good ≤ (a+b)^free * a^forced := by
  induction free generalizing good with
  | zero => simpa using point ab forced good h
  | succ free ih =>
    have branch (v : Bool) : mass a b (forced+free) (fun xs => good (v::xs)) ≤
        (a+b)^free * a^forced := by
      apply ih
      intro x y hx hy gx gy e
      exact (List.cons.inj (h (v::x) (v::y) (by simp [hx,Nat.add_assoc]) (by simp [hy,Nat.add_assoc]) gx gy
        (by simp [e]))).2
    rw [← Nat.add_assoc,mass,Nat.pow_succ, Nat.mul_comm ((a+b)^free),Nat.mul_assoc,
      Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (branch false))
      (Nat.mul_le_mul_left _ (branch true))

end LinearMatroid.PinnedBits
