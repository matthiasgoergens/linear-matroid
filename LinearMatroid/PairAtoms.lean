import LinearMatroid.ImprovingCuts

/-! Decode consecutive pivotal pairs from the rank oracle alone.
Use an arbitrary full enumeration of the local ground set. -/
namespace LinearMatroid.PairAtoms
open Classical Freeze LocalOrder
noncomputable section
variable {α : Type}

def count (xs : List α) (U : Mask α) := (xs.filter (fun x => decide (U x))).length

def tight (M : Rank α) (xs : List α) (U : Mask α) := count xs U = 2*M.r U

def same (M : Rank α) (xs : List α) (x y : α) :=
  ∀ U, tight M xs U → (U x ↔ U y)

theorem modular (xs : List α) (A B : Mask α) :
    count xs (join A B) + count xs (fun x => A x ∧ B x) =
    count xs A + count xs B := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    unfold count at *
    by_cases ha : A x <;> by_cases hb : B x <;>
      simp [join,ha,hb] at * <;> omega

theorem unionTight (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (feas : ∀ A, count xs A ≤ 2*M.r A) (A B : Mask α)
    (ha : tight M xs A) (hb : tight M xs B) : tight M xs (join A B) := by
  let I := fun x => A x ∧ B x
  have h := dr M xs full (A := I) (B := A) (fun _ a => a.1) B
  rw [show join I B = B by funext x; simp only [I,join]; grind] at h
  have eq : count xs (join A B) + count xs I = count xs A + count xs B :=
    modular xs A B
  have := feas I
  have := feas (join A B)
  unfold tight at *
  omega

/-- No tight set can split a two-label layer between tight prefixes
by parity of tight sets. -/
theorem pair (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (feas : ∀ A, count xs A ≤ 2*M.r A)
    (P : Mask α) (x y : α) (lo : tight M xs P) (hi : tight M xs (add x (add y P)))
    (one : ∀ z, ¬P z → count xs (add z P) = count xs P + 1)
    (nx : ¬P x) (ny : ¬P y) : same M xs x y := by
  intro U hu
  have hu' := unionTight M xs full feas P U lo hu
  let V := add x (add y P)
  have ht := unionTight M xs full feas V (join P U) hi hu'
  have eq := modular xs V (join P U)
  have h : ¬ tight M xs (add x P) ∧ ¬ tight M xs (add y P) := by
    have := one x nx
    have := one y ny
    unfold tight at *
    omega
  have cut : tight M xs (fun i => V i ∧ join P U i) := by
    have a := dr M xs full (A := fun i => V i ∧ join P U i)
      (B := V) (fun _ t => t.1) (join P U)
    rw [show join (fun i => V i ∧ join P U i) (join P U) = join P U by
      funext i; simp only [join]; grind] at a
    have := feas (fun i => V i ∧ join P U i)
    change tight M xs V at hi
    unfold tight at *
    omega
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    rw [show (fun i => V i ∧ join P U i) = add x P by
      funext i; simp only [V,add,join]; grind] at cut
    exact h.1 cut
  · intro yes
    apply Classical.byContradiction
    intro no
    rw [show (fun i => V i ∧ join P U i) = add y P by
      funext i; simp only [V,add,join]; grind] at cut
    exact h.2 cut

end
end LinearMatroid.PairAtoms
