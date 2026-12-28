import Std

/-! Deterministic parts of the menu argument in BATCH_SEEDS.md. -/
namespace LinearMatroid.BatchSeeds
variable {V : Type}

/-- The first rectangle, with its right side consisting of slot
names. Multiplicity is handled when finding the hitting edge. -/
theorem tail (p q : V → Nat) (x : V) (A S : V → Prop)
    (hit : ∃ i j, A i ∧ S j ∧ (p i < p j → q i < q j))
    (old : ∀ i j, A i → S j → p i < p j)
    (later : ∀ i, A i → q x < q i) :
    ∃ j, S j ∧ q x < q j := by
  obtain ⟨i,j,hi,hj,h⟩ := hit
  exact ⟨j,hj,Nat.lt_trans (later i hi) (h (old i j hi hj))⟩

theorem bridge (p q : V → Nat) (x y : V) (S T : V → Prop)
    (hit : ∃ i j, S i ∧ T j ∧ (p i < p j → q i < q j))
    (old : ∀ i j, S i → T j → p i < p j)
    (later : ∀ i, S i → q x < q i)
    (earlier : ∀ j, T j → q j < q y) :
    q x < q y := by
  obtain ⟨i,j,hi,hj,h⟩ := hit
  exact Nat.lt_trans (later i hi) (Nat.lt_trans (h (old i j hi hj)) (earlier j hj))

/-- Budget scaled by 4096 to keep the expected loss integral. -/
theorem budget (B c n p h : Nat) (big : 4096 ≤ B) (classes : c ≤ 4*p)
    (size : p*B ≤ 2*n) (ceil : 4096*h ≤ B+4095) :
    96 * (4096 * (2*h*c) + B*c) ≤ 4096*n := by
  have h1 := Nat.mul_le_mul_right c (show 4096*h ≤ 2*B by omega)
  have h2 := Nat.mul_le_mul_left B classes
  rw [Nat.mul_assoc, Nat.mul_assoc] at h1
  rw [Nat.mul_left_comm, Nat.mul_comm B p] at h2
  rw [Nat.mul_assoc 2 h c]
  omega

end LinearMatroid.BatchSeeds
