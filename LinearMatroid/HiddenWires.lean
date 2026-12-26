import LinearMatroid.HiddenSample

/-! Training on simultaneous failures of hidden rules. -/
namespace LinearMatroid.HiddenWires
open Classical Repair
noncomputable section
variable {α : Type}
variable (M : Rank α) (L : α → Mask α) (T : α → List α)

/-- Test against the entire sample except x, together with the context
and short list. The sample may contain both rows and outsiders. -/
def miss (s : Mask α) (x : α) : Prop :=
  let A := fun y => (s y ∧ y ≠ x) ∨ L x y ∨ y ∈ T x
  M.r A < M.r (add x A)

def paid (s : Mask α) (x : α) :=
  miss M L T s x ∧ ∀ y ∈ x :: T x, s y

/-- Simultaneous rank tests. Even later selected outsiders and all
their short explanations are included in the conditioning set. -/
def independent (U : Mask α) : Prop :=
  ∀ x, U x →
    let A := fun y => (U y ∧ y ≠ x) ∨ L x y ∨ ∃ z, U z ∧ y ∈ T z
    M.r A < M.r (add x A)

theorem pack (s : Mask α) (G : Mask α)
    (sep : ∀ x z, G x → G z → x ∉ T z) :
    independent M L T (fun x => G x ∧ paid M L T s x) := by
  intro x hx
  apply Rank.smaller _ hx.2.1
  intro y hy
  rcases hy with ⟨h,ne⟩ | h | ⟨z,hz,h⟩
  · exact .inl ⟨h.2.2 y (by simp),ne⟩
  · exact .inr (.inl h)
  · exact .inl ⟨hz.2.2 y (by simp [h]),fun eq => sep x z hx.1 hz.1 (eq ▸ h)⟩

theorem training (xs : List α) (nd : xs.Nodup) (full : ∀ x, x ∈ xs)
    (c k d : Nat) (G : Mask α)
    (sep : ∀ x z, G x → G z → x ∉ T z)
    (short : ∀ x, G x → (T x).Nodup ∧ (T x).length ≤ k)
    (cap : ∀ U, Sub U G → independent M L T U → sizeOfMask U xs ≤ d) :
    massD c xs (fun s => sizeOfMask (fun x => G x ∧ miss M L T s x) xs) ≤
      (c+1)^(k+1) * massD c xs (fun _ => d) := by
  let f := fun x s => if G x ∧ miss M L T s x then 1 else 0
  let g := fun x s => if G x ∧ paid M L T s x then 1 else 0
  have point (x) : massD c xs (f x) ≤ (c+1)^(k+1) * massD c xs (g x) := by
    by_cases hx : G x
    · obtain ⟨ht,hl⟩ := short x hx
      have e := HiddenSample.bundle c xs nd (x :: T x)
        (List.nodup_cons.mpr ⟨sep x x hx hx,ht⟩) (fun y _ => full y) (f x)
        (by
          intro y hy s
          have eq : (fun z => (add y s z ∧ z ≠ x) ∨ L x z ∨ z ∈ T x) =
              (fun z => (s z ∧ z ≠ x) ∨ L x z ∨ z ∈ T x) := by
            funext z; simp only [add,List.mem_cons] at *; grind
          simp only [f,miss,eq]; grind)
      have a : (fun s => if ∀ y ∈ x :: T x, s y then f x s else 0) = g x := by
        funext s; simp only [f,g,paid]; grind
      rw [a,List.length_cons] at e
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    · simp only [f,g,hx,false_and,↓reduceIte]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have bound (ys : List α) :
      massD c xs (fun s => sizeOfMask (fun x => G x ∧ miss M L T s x) ys) ≤
      (c+1)^(k+1) * massD c xs (fun s => sizeOfMask (fun x => G x ∧ paid M L T s x) ys) := by
    induction ys with
    | nil => exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    | cons x t ih =>
      simp only [sizeOfMask,tally,plus,Nat.mul_add]
      have h := point x
      simp only [f,g] at h
      apply Nat.add_le_add _ ih
      have e : ∀ (a : Prop) (d : Decidable a), @ite Nat a d 1 0 = @ite Nat a (propDecidable a) 1 0 := by intros; grind
      simp only [e] at h ⊢
      exact h
  exact Nat.le_trans (bound xs) (Nat.mul_le_mul_left _ (mono c xs _ _
    (fun s => cap _ (fun _ e => e.1) (pack M L T s G sep))))

end
end LinearMatroid.HiddenWires
