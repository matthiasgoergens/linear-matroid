import LinearMatroid.SharedSample

/-! One sorted sample supplies a threshold at each outsider for
every listed basis. Probe quantiles of the surviving thresholds. -/
namespace LinearMatroid.ThresholdList
open Classical SharedSample LocalOrder
noncomputable section
variable {α : Type}

def violates (M : Rank α) (B S : Mask α) (x : α) (t : List α) :=
  ¬ B x ∧ pick M (frozen B S) (fun y => B y ∧ S y ∨ y = x) x t

theorem initial (M : Rank α) (B S : Mask α) (x : α) (t u : List α)
    (sub : ∀ y, y ∈ u → B y → S y → y ∈ t)
    (fresh : x ∉ u) (v : violates M B S x t) : violates M B S x u := by
  refine ⟨v.1,v.2.1,Rank.smaller ?_ v.2.2⟩
  intro y h
  rcases h with a | ⟨m,a | rfl⟩
  · exact Or.inl a
  · exact Or.inr ⟨sub y m a.1 a.2,Or.inl a⟩
  · contradiction

/-- If the cheaper basis elements already span x, no sample can
reject this basis at x. -/
theorem sound (M : Rank α) (B S : Mask α) (x : α) (t : List α)
    (ok : ¬B x → M.r (add x (seen B t)) ≤ M.r (seen B t)) :
    ¬violates M B S x t := by
  intro v
  apply Nat.not_lt.mpr (ok v.1)
  refine Rank.smaller ?_ v.2.2
  intro y h
  by_cases s : S y
  · exact Or.inr ⟨h.1,Or.inl ⟨h.2,s⟩⟩
  · exact Or.inl ⟨h.2,s⟩

theorem witnesses (M : Rank α) (B S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (basis : M.r (frozen B S) + sizeOfMask (fun y => B y ∧ S y) xs =
      M.r allItems) :
    tally (fun x t => S x ∧ B x ∧ ¬ takeItem M allItems x t) xs ≤
      tally (violates M B S) xs := by
  have h := rows M B S xs full basis
  simp only [and_left_comm] at h ⊢
  apply Nat.le_trans h
  clear h full basis
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp (o : outsider M B S x t) : violates M B S x t := by
      refine ⟨o.1,Or.inr rfl,Rank.smaller ?_ o.2.2⟩
      intro y a
      rcases a with b | ⟨m,b | rfl⟩
      · exact Or.inl b
      · exact Or.inr ⟨m,fun f => f.2 b.2⟩
      · exact Or.inr ⟨m,o.2.1⟩
    rw [tally,tally]
    split <;> split <;> grind

theorem laplace (M : Rank α) (B : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (basis : ∀ S, M.r (frozen B S) + sizeOfMask (fun y => B y ∧ S y) xs =
      M.r allItems)
    (p z : Rat) (lo : 0 ≤ p) (hi : p ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 1) :
    avg p xs (fun S => z ^ tally (violates M B S) xs) ≤
      (1-p+p*z) ^ tally (fun x t => B x ∧ ¬ takeItem M allItems x t) xs := by
  rw [←thin p z xs nd (fun x t => B x ∧ ¬ takeItem M allItems x t)]
  apply monotone p lo hi
  intro S
  have aux (a b : Nat) (e : a ≤ b) : z^b ≤ z^a := by
    induction e with
    | refl => exact Rat.le_refl
    | @step n h ih =>
      rw [Rat.pow_succ]
      have := Rat.mul_le_mul_of_nonneg_left zh (Rat.pow_nonneg (n := n) zl)
      grind
  exact aux _ _ (witnesses M B S xs full (basis S))

/-- In decreasing threshold order the violations form an initial segment.
A comparison at one-based index k is exactly the test k ≤ v. -/
inductive Scan : Nat → Nat → Nat → Nat → Prop
  | stop {d l v : Nat} (small : d * v < l) : Scan d l v 0
  | drop {d l v k removed : Nat} (hit : k ≤ v) (charge : l ≤ d * k)
      (tail : Scan d (l-k) (v-k) removed) : Scan d l v (k+removed)

/-- At quantile 1/d we miss less than 1/d of the original mass. -/
theorem coverage {d l v removed : Nat} (s : Scan d l v removed) :
    removed ≤ v ∧ d*v < d*removed + l := by
  induction s with
  | stop h => simp [h]
  | @drop l v k r hit _ _ ih =>
    have e : v = k + (v-k) := by omega
    have eq := congrArg (fun t => d*t) e
    simp only [Nat.mul_add] at eq ⊢
    omega

end
end LinearMatroid.ThresholdList
