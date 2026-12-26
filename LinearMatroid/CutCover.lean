import LinearMatroid.ArrowCut
import LinearMatroid.Nomination

/-! Two probes give a cover of all separated uncertified exchanges.
See CUT_COVER.md. Time coordinates leave room for two sentinels. -/
namespace LinearMatroid.CutCover

variable {α : Type} {edge : α → α → Prop} {t L U : α → Nat}

/-- edge y x means that winner y can be replaced by outsider x
and the two labels have different hidden colours. -/
def firstBad (edge : α → α → Prop) (t L : α → Nat) (x : α) :=
  ∃ y, edge y x ∧ L x < t y

def secondBad (edge : α → α → Prop) (t L U : α → Nat) (y : α) :=
  ∃ x, edge y x ∧ ¬firstBad edge t L x ∧ L x < U y

theorem cover {x y : α} (e : edge y x)
    (openEdge : ¬ U y ≤ L x) :
    firstBad edge t L x ∨ secondBad edge t L U y := by
  by_cases bad : firstBad edge t L x
  · exact .inl bad
  exact .inr ⟨x,e,bad,Nat.lt_of_not_ge openEdge⟩

/-- The opposite side knows the actual maximum for the first probe. -/
theorem firstGuess {x z : α} (early : ∀ y, edge y x → t y < t x)
    (mem : edge z x) (latest : ∀ y, edge y x → t y ≤ t z)
    (bad : firstBad edge t L x) :
    L x < t z ∧ t z < t x := by
  obtain ⟨y,e,h⟩ := bad
  exact ⟨Nat.lt_of_lt_of_le h (latest y e), early z mem⟩

/-- The minimum frozen lower boundary among remaining neighbours
is an anchor or a promoted point. It can equal y, in which case y
is itself a point and cannot have an unresolved edge. -/
theorem secondGuess {y z : α}
    (point : ∀ x, t y = L x → U y = t y)
    (mem : edge y z) (kept : ¬firstBad edge t L z)
    (earliest : ∀ x, edge y x → ¬firstBad edge t L x → L z ≤ L x)
    (bad : secondBad edge t L U y) :
    t y < L z ∧ L z < U y := by
  obtain ⟨x,e,h,u⟩ := bad
  have low : t y ≤ L z := Nat.le_of_not_gt fun h => kept ⟨y,mem,h⟩
  have high := Nat.lt_of_le_of_lt (earliest x e h) u
  exact ⟨Nat.lt_of_le_of_ne low (fun eq => by have := point z eq; omega), high⟩

/-- A matching fixed without the cut. Assign each separated edge
to its first failed endpoint. Distinct edges have distinct charges. -/
theorem charge {x y a b : α}
    (e : edge y x) (f : edge a b)
    (openE : ¬ U y ≤ L x) (openF : ¬ U a ≤ L b)
    (disjoint : y ≠ a ∧ y ≠ b ∧ x ≠ a ∧ x ≠ b) :
    ∃ i j, i ≠ j ∧ (firstBad edge t L i ∨ secondBad edge t L U i) ∧
                    (firstBad edge t L j ∨ secondBad edge t L U j) := by
  rcases cover (t := t) e openE with p|p <;>
    rcases cover (t := t) f openF with q|q
  · exact ⟨x,b,disjoint.2.2.2,.inl p,.inl q⟩
  · exact ⟨x,a,disjoint.2.2.1,.inl p,.inr q⟩
  · exact ⟨y,b,disjoint.2.1,.inr p,.inl q⟩
  · exact ⟨y,a,disjoint.1,.inr p,.inr q⟩

/-- Start nominations with the covered outsiders already suspended.
budget is an upper bound on the nonnegative part of the best score. -/
theorem suspended (h w : Nat → Nat) (d budget : Nat)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 3*h j + budget) :
    w d ≤ 4^d * (3*h 0 + budget) := by
  have bound (i : Nat) (le : i ≤ d) : 3*h i + budget ≤ 4^i * (3*h 0 + budget) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (4^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

/-- D = 4^d. V counts visits, Z sums positive scores and F
counts charges. Inequalities in common integer units. -/
theorem volume (n V Z F I K h m D : Nat)
    (repair : Z ≤ 2*n)
    (gain : V ≤ 4*D*Z + 32*D*h*F)
    (info : m*F ≤ I + K*V)
    (scale : 64*D*h*K ≤ m) (one : 1 ≤ K) :
    V ≤ 16*D*n + I := by
  have a := Nat.le_trans (Nat.mul_le_mul_right F scale) info
  rw [Nat.mul_assoc (64*D*h), Nat.mul_left_comm (64*D*h) K] at a
  have eq : 64*D*h = 2*(32*D*h) := by rw [← Nat.mul_assoc,← Nat.mul_assoc]
  rw [eq, Nat.mul_assoc 2] at a
  have b : 2*(32*D*h*F) ≤ I + V := by
    apply Nat.le_of_not_gt
    intro bad
    have c := Nat.mul_le_mul_left K (show I + V + 1 ≤ 2*(32*D*h*F) by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at c
    have := Nat.le_mul_of_pos_left I one
    omega
  have c := Nat.mul_le_mul_left (4*D) repair
  rw [← Nat.mul_assoc,Nat.mul_right_comm 4 D 2] at c
  rw [show 16*D = 2*(4*2*D) by rw [← Nat.mul_assoc]]
  rw [Nat.mul_assoc 2]
  omega

end LinearMatroid.CutCover
