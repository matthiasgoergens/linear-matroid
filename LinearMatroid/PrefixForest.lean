import LinearMatroid.PublicForest

namespace LinearMatroid.MaskSpan
open SplitCode ForestCount
variable {n H : Nat}

/-- Bounds for the difference of the base-four parts of two keys. -/
private theorem bounds (a b : List Bool) (len : a.length = b.length)
    (mono : suffix n a ≤ suffix n b) (d : Nat) :
    let s := n * 4^(a.length - d)
    let g := suffix n b - suffix n a
    (a.take d = b.take d → 3*g + n ≤ s) ∧
    (a.take d ≠ b.take d → 2*s + n ≤ 3*g) := by
  induction d generalizing a b with
  | zero =>
    simp only [List.take_zero, Nat.sub_zero]
    have := span n b
    rw [← len] at this
    exact ⟨fun _ => by omega, fun ne => (ne rfl).elim⟩
  | succ d ih =>
    cases a with
    | nil =>
      cases b <;> simp_all [suffix]
    | cons x a =>
      cases b with
      | nil => simp at len
      | cons y b =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        simp only [suffix, ← len] at mono
        simp only [suffix, List.length_cons, List.take_succ_cons, List.cons.injEq,
          Nat.succ_sub_succ_eq_sub, ← len]
        by_cases eq : x = y
        · subst y
          have rec' := ih a b len (by omega)
          simpa [Nat.add_sub_add_left] using rec'
        have scale := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (n := 4)
          (by decide) (Nat.sub_le a.length d))
        have ha := span n a
        have hb := span n b
        rw [← len] at hb
        cases x <;> cases y <;> simp_all <;> omega

def potential (W : Fin n → List Bool) (rank : Fin n → Fin n) (x : Fin n) : Int :=
  (suffix n (W x) : Int) + (rank x).val

def inside (W : Fin n → List Bool) (d : Nat) (e : Fin n × Fin n) :=
  (W e.1).take d = (W e.2).take d

/-- One public record suffices for connectivity at all word prefixes. -/
theorem prefixRecord (graph : (Fin n → Bool) → Edges n) (b : Fin n → Bool)
    (orient : ∀ e ∈ graph b, b e.1 = true ∧ b e.2 = false)
    (W : Fin n → List Bool) (rank : Fin n → Fin n) (len : ∀ x, (W x).length = H)
    (ordered : ∀ e ∈ graph b, suffix n (W e.1) ≤ suffix n (W e.2) ∧
      (rank e.1).val < (rank e.2).val) :
    ∃ r : Record n 0 (fun a => spans (graph a)) tie, r.basis = b ∧
      ∀ d P, (∀ a ∈ r.forest, inside W d a → flat P a) →
        ∀ e ∈ graph b, inside W d e → flat P e := by
  have pos : ∀ e ∈ graph b, 0 < gap (potential W rank) e := by
    intro e he
    obtain ⟨hw, hr⟩ := ordered e he
    unfold gap potential
    omega
  obtain ⟨r, rb, _, best'⟩ := record graph b (potential W rank) orient pos
  refine ⟨r, rb, ?_⟩
  intro d P hp e he same
  apply threshold best' pos e he P
  intro a ha cheap
  apply hp a ha
  apply Classical.byContradiction
  intro diff
  obtain ⟨aw, ar⟩ := ordered a (best'.1.1 ha)
  obtain ⟨ew, er⟩ := ordered e he
  have lower := (bounds _ _ ((len _).trans (len _).symm) aw d).2 diff
  have upper := (bounds _ _ ((len _).trans (len _).symm) ew d).1 same
  rw [len] at lower upper
  have scale := Nat.mul_le_mul_left n (Nat.one_le_pow (H-d) 4 (by decide))
  unfold gap potential at cheap
  omega

end LinearMatroid.MaskSpan
