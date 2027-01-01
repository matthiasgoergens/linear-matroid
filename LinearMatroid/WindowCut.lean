import LinearMatroid.Freeze

/-! The worst residual forecast at a cut of the true order. -/
namespace LinearMatroid.WindowCut
open Classical LocalOrder
variable {α : Type}

def fixed (G A : Mask α) : Mask α := fun x => G x ∧ ¬ A x

/-- Forecast in a minor, expanded by adjoining the contracted labels.
As in LocalOrder, lists run from expensive to cheap. -/
def win (M : Rank α) (G A : Mask α) (x : α) (t : List α) :=
  fixed G A x ∨ pick M (fixed G A) A x t

noncomputable def count (M : Rank α) (G A side : Mask α) (q : List α) :=
  tally (fun x t => side x ∧ win M G A x t) q

/-- Keep the side being counted unchanged. Elsewhere, unfreeze
winners and freeze losers. No earlier context can get larger. -/
theorem easier (M : Rank α) (G A B side : Mask α)
    (same : ∀ x, side x → (A x ↔ B x))
    (up : ∀ x, G x → A x → B x)
    (down : ∀ x, ¬G x → B x → A x) (q : List α) :
    count M G A side q ≤ count M G B side q := by
  unfold count
  induction q with
  | nil => simp [tally]
  | cons x t ih =>
    have sub : Sub (pool (fixed G B) B t) (pool (fixed G A) A t) := by
      intro z
      simp only [pool, fixed, seen]
      grind
    have implies : side x ∧ win M G A x t → side x ∧ win M G B x t := by
      rintro ⟨sx, hx⟩
      have eq := same x sx
      refine ⟨sx, ?_⟩
      rcases hx with hx|hx
      · exact Or.inl ⟨hx.1, fun b => hx.2 (eq.mpr b)⟩
      · exact Or.inr ⟨eq.mp hx.1, Rank.smaller sub hx.2⟩
    simp only [tally]
    grind

def crossing (G L : Mask α) : Mask α :=
  fun x => (L x ∧ G x) ∨ (¬L x ∧ ¬G x)

def halfway (G L A : Mask α) : Mask α :=
  fun x => (L x ∧ G x) ∨ (¬L x ∧ A x)

/-- The only cardinality premise is that the two expanded forecasts
have equal size (both are bases). -/
theorem extremal (M : Rank α) (G L A : Mask α) (q : List α)
    (size : count M G A L q + count M G A (fun x => ¬L x) q =
      count M G (halfway G L A) L q +
      count M G (halfway G L A) (fun x => ¬L x) q) :
    count M G (crossing G L) L q ≤ count M G A L q := by
  have h := easier M G A (halfway G L A) (fun x => ¬L x)
    (by unfold halfway; grind) (by unfold halfway; grind)
    (by unfold halfway; grind) q
  have j := easier M G (crossing G L) (halfway G L A) L
    (by unfold halfway crossing; grind) (by unfold halfway crossing; grind)
    (by unfold halfway crossing; grind) q
  omega

/-- A live cell crossing a cut of the coarser reference partition
can be charged to that boundary. -/
theorem straddlers (a n k bad : Nat) (large : k*k ≤ n)
    (cells : bad ≤ k*a) (balanced : a*(k*k) ≤ n+k*k) :
    bad*k ≤ 2*n := by
  have h := Nat.mul_le_mul_right k cells
  rw [show k*a*k = a*(k*k) by ac_rfl] at h
  omega

end LinearMatroid.WindowCut
