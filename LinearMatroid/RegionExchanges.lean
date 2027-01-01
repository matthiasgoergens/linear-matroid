import Std

/-! Error transport along a given improving exchange matching. -/
namespace LinearMatroid.RegionExchanges

variable {α : Type}

-- A pair (y,x) removes y and adds x. Unchanged labels cancel.
def loss (G : α → Bool) (p : α × α) : Nat :=
  (if G p.1 then 1 else 0) + (if G p.2 then 0 else 1)

def harmful (G : α → Bool) (p : α × α) : Bool :=
  G p.1 && !G p.2

theorem transport (G : α → Bool) (ps : List (α × α)) :
    (ps.map (loss G)).sum ≤ (ps.map (fun p => loss G p.swap)).sum +
      2 * (ps.filter (harmful G)).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨y,x⟩
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hy : G y <;> cases hx : G x <;>
      simp [loss, harmful, hy, hx] at * <;> omega

/-- All harmful pairs have a triangular pattern of missing global exchanges. -/
theorem holes (G : α → Bool) (cost : α → Nat) (lift : α → α → Prop)
    (opt : ∀ y x, G y = true → G x = false → lift y x → cost y ≤ cost x)
    (ps : List (α × α)) (improve : ∀ p ∈ ps, cost p.2 < cost p.1)
    (p q : α × α) (hp : p ∈ ps.filter (harmful G))
    (hq : q ∈ ps.filter (harmful G)) (order : cost p.2 ≤ cost q.2) :
    ¬ lift q.1 p.2 := by
  simp [harmful] at hp hq
  intro h
  have := opt q.1 p.2 hq.2.1 hp.2.2 h
  have := improve q hq.1
  omega

/-- In any union of groups, counts before the local swap are t*c.
A single extra slot fits only if an entire physical label fits. -/
theorem integralLift (t c r : Nat)
    (h : t*c + 1 ≤ t*r) : c+1 ≤ r := by
  apply Classical.byContradiction
  intro hn
  have := Nat.mul_le_mul_left t (show r ≤ c by omega)
  omega

/-- Index the inequalities by unions of regions. The two hypotheses
are feasibility of the original physical solution and of the swapped
slot solution. The conclusion is feasibility of the physical swap. -/
theorem exchange (t : Nat) (count cap : α → Nat) (insideY insideX : α → Bool)
    (base : ∀ u, count u ≤ cap u)
    (slots : ∀ u, t * count u + (insideX u).toNat ≤
      t * cap u + (insideY u).toNat) (u : α) :
    count u + (insideX u).toNat ≤ cap u + (insideY u).toNat := by
  have h := slots u
  have b := base u
  cases hy : insideY u <;> cases hx : insideX u <;>
    simp [hx, hy] at h ⊢ <;> first | omega | exact integralLift t _ _ h

/-- Two patterns of t*c ones on t*d occurrences with overlap z. -/
theorem minority (t c d z : Nat)
    (union : t*c + t*c ≤ t*d + z) :
    t*c + t*c - 2*z ≤ t * (2 * min c (d-c)) := by
  rw [← Nat.mul_assoc, Nat.mul_comm t 2, Nat.mul_assoc]
  rcases Nat.le_total c (d-c) with h | h
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right h, Nat.mul_sub]
    omega

end LinearMatroid.RegionExchanges
