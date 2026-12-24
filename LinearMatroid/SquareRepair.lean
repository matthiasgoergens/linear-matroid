import LinearMatroid.Repair

/-! Share the first sampled face across primal and dual filters. -/
namespace LinearMatroid.SquareRepair
open LocalOrder Freeze Classical
noncomputable section
variable {α : Type}

/-- U = contracted rows, W = allowed outsiders. The rows not
contracted are always present. -/
def corner (M : Rank α) (B U W : Mask α) :=
  pick M U (fun x => (B x ∧ ¬ U x) ∨ W x)

theorem release (M : Rank α) (B U W : Mask α)
    (x : α) (t : List α)
    (h : corner M B U W x t) : takeItem M (join B W) x t := by
  refine ⟨?_,Rank.smaller ?_ h.2⟩
  · rcases h.1 with p | p
    · exact .inl p.1
    · exact .inr p
  · intro y hy
    by_cases u : U y
    · exact .inl u
    exact .inr ⟨hy.1,Or.imp_left (fun b => ⟨b,u⟩) hy.2⟩

theorem restore (M : Rank α) (B U W X : Mask α) (more : Sub W X)
    (x : α) (t : List α) (b : B x) (u : ¬ U x)
    (loser : ¬ corner M B U W x t) : ¬ corner M B U X x t := by
  intro win
  apply loser
  refine ⟨.inl ⟨b,u⟩, Rank.smaller ?_ win.2⟩
  intro y hy
  exact Or.imp_right (fun v => ⟨v.1,Or.imp_right (more y) v.2⟩) hy

/-- The outside mistakes in the shared call reappear in the
row expansion and can be fixed there. Those in the column expansion
can be fixed in the final call. This statement also applies to row
mistakes in the reversed dual. -/
theorem cancel (P Q R G : α → List α → Prop) (xs : List α)
    (first : ∀ x t, P x t → Q x t) (last : ∀ x t, R x t → G x t) :
    tally P xs + tally (fun x t => Q x t ∧ ¬ P x t) xs +
      tally R xs + tally (fun x t => G x t ∧ ¬ R x t) xs =
    tally Q xs + tally G xs := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have := first x t
    have := last x t
    simp only [tally]
    split <;> split <;> split <;> split <;> split <;> split <;> grind

theorem outside (M : Rank α) (B U T : Mask α)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    let err := fun (J : α → List α → Prop) x t => ¬ B x ∧ J x t
    let P := err (corner M B U T)
    let Q := err (takeItem M (join B T))
    let R := err (corner M B U allItems)
    let G := err (takeItem M allItems)
    tally P xs + tally (fun x t => Q x t ∧ ¬ P x t) xs +
      tally R xs + tally (fun x t => G x t ∧ ¬ R x t) xs ≤ 2 * tally G xs := by
  intro err P Q R G
  have a (x t) (h : P x t) : Q x t := ⟨h.1,release M B U T x t h.2⟩
  have b (x t) (h : R x t) : G x t := by
    have w := release M B U allItems x t h.2
    rw [show join B allItems = allItems by funext y; simp [join,allItems]] at w
    exact ⟨h.1,w⟩
  rw [cancel P Q R G xs a b]
  have bound : tally Q xs ≤ tally G xs :=
    Repair.inherit_error M B (join B T) allItems (fun _ h => .inl h)
      (fun _ _ => trivial) xs full
  omega
end

/-- Sizes after scaling averages to a common denominator. The
samples appear twice. Each direction has two filtered lists. -/
theorem size (D n s a b v u w z m : Nat) (sampling : 4*D*s ≤ n)
    (rows : v ≤ 4*D*b) (cols : u ≤ 4*D*a)
    (lastRows : w ≤ 4*D*b) (lastCols : z ≤ 4*D*a)
    (live : m ≤ 2*s+v+u+w+z) :
    2*D*m ≤ n + 16*D*D*(a+b) := by
  have h := Nat.mul_le_mul_left (2*D)
    (show m ≤ 2*s + 8*D*(a+b) by simp only [Nat.mul_add,Nat.mul_assoc] at *; omega)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h sampling ⊢
  simp only [← Nat.mul_assoc] at h sampling ⊢
  omega

theorem charge (D L n m k q a : Nat) (pos : 0 < D) (small : D ≤ L)
    (children : 2*D*m ≤ n + 16*D*D*k)
    (cost : D*q ≤ D*n + (2*D+L)*m + D*2*a*L*k) :
    D*D*q ≤ (2*D*D+L)*n + D*D*(2*a+24)*L*k := by
  have h := Nat.mul_le_mul_left (2*D+L) children
  have u := Nat.mul_le_mul_left (2*D) cost
  have v := Nat.mul_le_mul_right n (show 2*D ≤ 2*D*D from Nat.le_mul_of_pos_right _ pos)
  have w := Nat.mul_le_mul_right (32*D*D*k) small
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h u v w ⊢
  simp only [← Nat.mul_assoc] at h u v w ⊢
  omega
/-- Refined size bound in one direction. For example x is p times the expected outsider sample size,
sample rate p/q at most one half, errors a at the root and i,j,h
at corners 0,1,2. m counts all live outsider labels across children.
Inputs are expectations scaled to a common integer denominator. -/
theorem direction (x p q a i j h m : Nat)
    (rate : 2*p ≤ q) (shared : i ≤ h) (first : i ≤ a) (last : j ≤ a)
    (identity : p*(m+i+h) = 2*x + q*(i+j)) :
    p*m + 2*p*a ≤ 2*x + 2*q*a := by
  have := Nat.mul_le_mul_left p shared
  have := Nat.mul_le_mul_left q last
  have gap := Nat.mul_le_mul_right (a-i) rate
  have := Nat.mul_le_mul_right a rate
  have := Nat.mul_le_mul_right i rate
  have z := Nat.mul_le_mul_left (2*p) first
  have y := Nat.mul_le_mul_left q first
  rw [Nat.mul_sub, Nat.mul_sub] at gap
  simp only [Nat.mul_add, Nat.mul_assoc] at *
  omega

/-- Rate 2/7. k is the expected number of wrong membership bits.
A positive linear margin in 3n - 35k implies geometric decay. -/
theorem fresh (n k m gap : Nat) (bound : 7*m ≤ 4*n + 35*k)
    (quality : 35*k + gap ≤ 3*n) : 7*m + gap ≤ 7*n := by omega

end LinearMatroid.SquareRepair
