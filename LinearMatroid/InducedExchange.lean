import LinearMatroid.ExchangeCuts
namespace LinearMatroid.Runnable.ExchangeCuts

variable {r : List Nat → Nat} (law : Lawful r)
include law

theorem blockDiminish (L : List Nat) {A B : List Nat} (sub : A ⊆ B) :
    r (L ++ B) + r A ≤ r (L ++ A) + r B := by
  induction L with
  | nil => simp [Nat.add_comm]
  | cons x l ih =>
    have := law.diminish x (l ++ A) (l ++ B) (by intro z; simp; grind)
    simp only [List.cons_append]
    omega

variable {C E B : List Nat} {p : Nat → Bool}
local notation "¬ₚ" p:max => (fun i : Nat => !(p i))

/-- A tight initial segment splits a basis into two bases. -/
theorem children (b : Basis r C E B)
    (h : r (E.filter p ++ C) = r C + (B.filter p).length) :
    Basis r C (E.filter p) (B.filter p) ∧
    Basis r (E.filter p ++ C) (E.filter (¬ₚ p)) (B.filter (¬ₚ p)) := by
  have s := b.1
  have l := (List.filter_append_perm p B).length_eq
  rw [List.length_append] at l
  have low := restrictInd law b p
  have full := law.ext (E.filter (¬ₚ p) ++ (E.filter p ++ C)) (E ++ C)
    (by intro x; simp; cases p x <;> simp)
  have a := mono law (A := B ++ C) (B := B.filter (¬ₚ p) ++ (E.filter p ++ C))
    (by intro x; simp; cases px : p x <;> simp <;> grind)
  have z := mono law (A := B.filter (¬ₚ p) ++ (E.filter p ++ C)) (B := E ++ C)
    (by intro x; simp; grind)
  have := b.2.2
  exact ⟨⟨by intro x; simp; grind, b.2.1.filter _, low, by omega⟩,
    ⟨by intro x; simp; grind, b.2.1.filter _, by omega, by omega⟩⟩

/-- Every subset of the low side gains all the high basis elements. -/
theorem extendLow (b : Basis r C E B)
    (h : r (E.filter p ++ C) = r C + (B.filter p).length)
    {A : List Nat} (sub : A ⊆ E.filter p ++ C) :
    r (B.filter (¬ₚ p) ++ A) = r A + (B.filter (¬ₚ p)).length := by
  have hi := (children law b h).2.2.2.1
  have := blockDiminish law (B.filter (¬ₚ p)) sub
  have := addBound law (B.filter (¬ₚ p)) A
  omega

theorem replaceLow (b : Basis r C E B)
    (h : r (E.filter p ++ C) = r C + (B.filter p).length) (L : List Nat) :
    r (L ++ (B.filter p ++ C)) = r (L ++ (E.filter p ++ C)) := by
  have s := b.1
  have sub : B.filter p ++ C ⊆ E.filter p ++ C := by intro x; simp; grind
  have := blockDiminish law L sub
  have := mono law (A := L ++ (B.filter p ++ C)) (B := L ++ (E.filter p ++ C))
    (by intro x; simp; grind)
  have := restrictInd law b p
  omega

theorem lowEdges (b : Basis r C E B)
    (h : r (E.filter p ++ C) = r C + (B.filter p).length) (x y : Nat) :
    Exchange r C (E.filter p) (B.filter p) x y ↔
      Exchange r C E B x y ∧ p x = true ∧ p y = true := by
  by_cases hx : p x = true
  · by_cases hy : y ∈ E.filter p
    · have py := List.mem_filter.mp hy
      have s := b.1
      have a := extendLow law b h (A := y :: ((B.filter p).filter (· != x) ++ C))
        (by intro z; simp; grind)
      have c := extendLow law b h (A := B.filter p ++ C) (by intro z; simp; grind)
      rw [law.ext _ (y :: (B.filter (· != x) ++ C))
        (by intro z; simp; cases pz : p z <;> simp <;> grind)] at a
      rw [law.ext _ (B ++ C) (by intro z; simp; cases p z <;> simp)] at c
      simp only [Exchange, List.mem_filter]
      grind
    · simp only [Exchange, List.mem_filter] at *
      grind
  · simp [Exchange,hx]

theorem highEdges (b : Basis r C E B)
    (h : r (E.filter p ++ C) = r C + (B.filter p).length) (x y : Nat) :
    Exchange r (E.filter p ++ C) (E.filter (¬ₚ p)) (B.filter (¬ₚ p)) x y ↔
      Exchange r C E B x y ∧ p x = false ∧ p y = false := by
  cases hx : p x with
  | true => simp [Exchange,hx]
  | false =>
    cases hy : p y with
    | true => simp [Exchange,hy]
    | false =>
      have a := replaceLow law b h (y :: ((B.filter (¬ₚ p)).filter (· != x)))
      have c := replaceLow law b h (B.filter (¬ₚ p))
      rw [law.ext _ (y :: (B.filter (· != x) ++ C))
        (by intro z; simp; cases pz : p z <;> simp <;> grind)] at a
      rw [law.ext _ (B ++ C) (by intro z; simp; cases p z <;> simp)] at c
      simp only [List.cons_append] at a
      simp [Exchange, hx, hy, a, c]

end LinearMatroid.Runnable.ExchangeCuts
