import LinearMatroid.RivalBlocks

/-! Local proof obligations for simultaneous fractional tree preparation.
Weights in the accounting lemmas use common integer units. -/
namespace LinearMatroid.SharedReps

/-- Every still reversed edge has a price even when its total weight
is arbitrarily large. Each covering tree must already be internal
or have charged one of its endpoints. -/
theorem reversedMass {T : Type} (ts : List T) (w together chargedX chargedY : T → Nat)
    (unit : Nat) (past : 2 * (ts.map together).sum < unit)
    (h : ∀ t ∈ ts, w t ≤ together t + chargedX t + chargedY t) :
    2 * (ts.map w).sum < unit + 2 * ((ts.map chargedX).sum + (ts.map chargedY).sum) := by
  have le : ∀ l : List T, (∀ t ∈ l, t ∈ ts) →
      (l.map w).sum ≤ (l.map together).sum + (l.map chargedX).sum + (l.map chargedY).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro sub
      have one : w a ≤ together a + chargedX a + chargedY a :=
        h a (sub a (by simp))
      specialize ih (fun t ht => sub t (by simp [ht]))
      simp only [List.map_cons, List.sum_cons]
      omega
  specialize le ts (fun _ h => h)
  omega

/-- Just before the first threshold crossing, some uncharged tree
still has the two endpoints in separate blocks. -/
theorem crossing {T : Type} (ts : List T) (w together chargedX chargedY : T → Nat)
    (unit : Nat) (mass : unit ≤ (ts.map w).sum)
    (past : 2 * (ts.map together).sum < unit)
    (x : 4 * (ts.map chargedX).sum < unit)
    (y : 4 * (ts.map chargedY).sum < unit) :
    ∃ t ∈ ts, together t + chargedX t + chargedY t < w t := by
  apply Classical.byContradiction
  intro h
  have bound := reversedMass ts w together chargedX chargedY unit past
    (fun t ht => Nat.le_of_not_gt (fun g => h ⟨t, ht, g⟩))
  omega

/-- Entries are (covered mass, combined endpoint charge). -/
theorem matchingMass (pairs : List (Nat × Nat)) (unit : Nat)
    (bound : ∀ p ∈ pairs, 2 * p.1 ≤ unit + 2 * p.2) :
    2 * (pairs.map Prod.fst).sum ≤ pairs.length * unit + 2 * (pairs.map Prod.snd).sum := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have one := bound p (by simp)
    specialize ih (fun q h => bound q (by simp [h]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- At most one draw can strictly beat all the others, even with ties. -/
theorem loneBest {I : Type} (value : I → Nat) (i j : I)
    (a : ∀ z, z ≠ i → value i < value z)
    (b : ∀ z, z ≠ j → value j < value z) : i = j := by
  by_cases eq : i = j
  · exact eq
  exact False.elim (Nat.lt_asymm (a j (Ne.symm eq)) (b i eq))

/-- A retained candidate in the gap rules out a good but violating jump. -/
theorem interval (old next localKey target z : Nat)
    (bad : target ≤ next) (good : next ≤ localKey)
    (lo : old ≤ z) (hi : z < target)
    (minimal : old ≤ z → localKey ≤ z) : False := by
  have := minimal lo
  omega

/-- Distinct violating keys in one block with targets across one cut. -/
theorem thinCharge {V : Type} (edge : V → V → Prop) (x y : Nat → V)
    (old dst : V → Nat) (m L k : Nat) (hL : 0 < L)
    (live : ∀ i j, i < j → j < m → edge (x j) (y i) → old (x j) < dst (y i))
    (thin : ∀ i j, i < j → j < m → old (x j) < dst (y i) → j < i + L)
    (width : ∀ f : Nat → Nat, (∀ i, i ≤ k → f i < m) →
      (∀ i j, i < j → j ≤ k → f i < f j) →
      ∃ i j, i < j ∧ j ≤ k ∧ edge (x (f j)) (y (f i))) :
    m ≤ k*L := by
  apply RivalBlocks.charge edge x y id m L k hL (fun _ _ lt _ => lt) _ width
  intro i j lt last e
  exact thin i j lt last (live i j lt last e)

theorem retention (n p active heavy sample : Nat) (hp : 0 < p)
    (run : 4*p ≤ n) (cap : p*active ≤ n)
    (heavyCost : 4*p*heavy ≤ n)
    (takeCount : sample = n / (4*p)) :
    2*p*(heavy + sample) ≤ n ∧ active ≤ 8*sample := by
  have lo : 4*p*sample ≤ n := by
    rw [takeCount]
    exact Nat.mul_div_le _ _
  have hi : n < 4*p*(sample+1) := by
    rw [takeCount]
    exact Nat.lt_mul_div_succ _ (by omega)
  constructor
  · rw [Nat.mul_add]
    simp only [Nat.mul_assoc] at *
    omega
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_succ] at hi
    have pos : 1 ≤ sample := by
      apply Classical.byContradiction
      intro h
      have zero : sample = 0 := by omega
      rw [zero, Nat.mul_zero] at hi
      omega
    have scale := Nat.mul_le_mul_left p pos
    rw [Nat.mul_one] at scale
    rw [Nat.mul_left_comm p 8 sample]
    simp only [Nat.mul_assoc] at *
    omega

end LinearMatroid.SharedReps
