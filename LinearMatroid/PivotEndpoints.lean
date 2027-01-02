import LinearMatroid.ChangedPivots

/-! Tracing fill through retired vertices, and paying for repeated endpoints. -/
namespace LinearMatroid.PivotEndpoints
variable {α : Type}

/-- Undirected walk with internal vertices in R. -/
inductive Via (E : α → α → Prop) (R : α → Prop) : α → α → Prop where
  | direct {a b} : E a b → Via E R a b
  | through {a b c} : Via E R a b → R b → Via E R b c → Via E R a c

variable {E F : α → α → Prop} {R : α → Prop} {x y z w : α}

theorem Via.weaken {S : α → Prop} (p : Via E R x y)
    (sub : ∀ i, R i → S i) : Via E S x y := by
  induction p with
  | direct e => exact .direct e
  | through _ h _ l r => exact .through l (sub _ h) r

theorem fill (old : ∀ a b, F a b → Via E R a b)
    (edge : F x y) (h : F z w ∨ F z x ∧ F y w) :
    Via E (fun i => R i ∨ i = x ∨ i = y) z w := by
  have lift (a b : α) (e : F a b) :=
    (old a b e).weaken (S := fun i => R i ∨ i = x ∨ i = y) (fun _ r => .inl r)
  rcases h with e | ⟨l,r⟩
  · exact lift z w e
  exact .through (lift z x l) (.inr (.inl rfl))
    (.through (lift x y edge) (.inr (.inr rfl)) (lift y w r))

/-- The first original neighbour is the target or can reach it through R. -/
theorem first (p : Via E R z w) :
    ∃ u, E z u ∧ (u = w ∨ R u ∧ Via E R u w) := by
  induction p with
  | direct e => exact ⟨_,e,.inl rfl⟩
  | through _ h q l _ =>
    obtain ⟨u,e,rfl | ⟨r,t⟩⟩ := l
    · exact ⟨u,e,.inr ⟨h,q⟩⟩
    exact ⟨u,e,.inr ⟨r,.through t h q⟩⟩

theorem saturated (deg : ChangedPivots.two E)
    (a : E x y) (b : E x z) (c : E x w) (diff : y ≠ z)
    (new : w ≠ y) (other : w ≠ z) : False := by
  have := deg x y z w a b c
  grind

/-- Each epoch spans six rounds. -/
theorem shrink (k : Nat → Nat) (step : ∀ i, 4 * k (i+1) ≤ 3 * k i) (i : Nat) :
    4 * k (i+6) ≤ k i := by
  have h := ChangedPivots.geometric (fun j => k (i+j)) (fun j => step (i+j)) 6
  dsimp at h
  omega

/-- Budget still available for the heavy part of a load. -/
def credit (j m : Nat) := (m.log2 + 1 - j) * m

theorem one (j m : Nat) : m + credit (j+1) m ≤ 2^j + credit j m := by
  unfold credit
  by_cases h : j ≤ m.log2
  · rw [show m.log2 + 1 - j = (m.log2 + 1 - (j+1)) + 1 by omega, Nat.add_mul]
    simp [Nat.add_comm]
  · have lt : m < 2^j := by
      by_cases z : m = 0
      · subst m; exact Nat.two_pow_pos _
      exact (Nat.log2_lt z).mp (by omega)
    rw [Nat.sub_eq_zero_of_le (show m.log2 + 1 ≤ j+1 by omega), Nat.zero_mul]
    omega

def reserve (j : Nat) (ms : List Nat) := (ms.map (credit j)).sum

theorem many (j : Nat) (ms : List Nat)
    (used : List Nat) (sub : used.Sublist ms) :
    used.sum + reserve (j+1) ms ≤ used.length * 2^j + reserve j ms := by
  induction sub with
  | slnil => simp [reserve]
  | cons m _ ih =>
    have h := Nat.mul_le_mul_right m
      (show m.log2 + 1 - (j+1) ≤ m.log2 + 1 - j by omega)
    simp only [reserve,List.map_cons,List.sum_cons,credit] at ih ⊢
    omega
  | cons_cons m _ ih =>
    have := one j m
    simp only [reserve,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
      Nat.one_mul] at ih ⊢
    omega

theorem epoch (j k next : Nat) (ms used : List Nat)
    (sub : used.Sublist ms) (few : used.length ≤ 10*k) (small : 4*next ≤ k) :
    used.sum + (20*next*2^(j+1) + reserve (j+1) ms) ≤
      20*k*2^j + reserve j ms := by
  have h := many j ms used sub
  have a := Nat.mul_le_mul_right (2^j) few
  have b := Nat.mul_le_mul_right (2^j) small
  rw [Nat.pow_succ,← Nat.mul_assoc]
  simp only [Nat.mul_assoc] at a b
  rw [Nat.mul_assoc 20 next, Nat.mul_assoc 20 k]
  omega

/-- Two surviving neighbours can be traced through one pivot to
two distinct neighbours before it. The common row z need not be sparse. -/
theorem tracePair (d : ∀ i j k, E x i → E x j → E x k → i = j ∨ i = k ∨ j = k) (pivot : E x y)
    (fillRule : ∀ i, F z i → i ≠ y ∧ (E z i ∨ E z y ∧ E x i))
    (a : F z w) {v : α} (b : F z v) (ne : w ≠ v) :
    (E z w ∧ E z v) ∨ (E z w ∧ E z y ∧ E x v) ∨
      (E z y ∧ E x w ∧ E z v) := by
  have := d y w v
  have := fillRule w a
  have := fillRule v b
  grind

/-- In the temporary exchange, an outside winner nominated from
the second row must have touched one of the two rows, and cannot
be the inserted column. -/
theorem pairSelf (win : α → Prop) (a b y p : α)
    (one : ∀ i, win i → E a i → i = y)
    (other : ∀ i, win i → E b i → i = y)
    (nom : p = a ∨ p = b ∨ win p ∧ p ≠ y ∧ (E a p ∨ E b p)) :
    p = a ∨ p = b := by
  grind

/-- At most one unpaired label per nominee. A failed pair
contains a label with at least two remaining contacts. -/
theorem halve (m next pairs singles failed bad k : Nat)
    (partition : 2*pairs + singles ≤ m)
    (few : singles ≤ 2*k) (fl : failed ≤ bad)
    (remove : next + pairs ≤ 2*pairs + singles + failed) :
    2*next ≤ m + 2*k + 2*bad := by omega

theorem amortize (m next k rest bad : Nat)
    (half : 2*next ≤ m + 2*k + 2*bad)
    (drop : 4*rest ≤ 3*k) :
    m + (2*next + 8*rest) ≤ 2*m + 8*k + 2*bad := by omega
end LinearMatroid.PivotEndpoints
