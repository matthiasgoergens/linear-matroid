import LinearMatroid.Freeze

/-! Stopping auxiliary prefix repair before convergence. -/
namespace LinearMatroid.TailVotes
open Classical LocalOrder Freeze
variable {α : Type}

/-- Full and intermediate deficits at a paired key. The starting
basis is all red. If the preceding gap has been exhausted, blue
cannot occur alone. Here priority means a blue rank gain implies
a red gain in the greedy scan, not just that red is examined first. -/
theorem singleton (i t before red both a b : Nat)
    (step : red ≤ before + 1) (priority : red < both → before < red)
    (full : before ≤ a + (before - i - t))
    (half : red ≤ b + (red - (i+1) - t))
    (bound : a ≤ before) (skip : a = b) (take : b < both) :
    t < before - i := by
  by_cases p : red < both
  · have := priority p
    omega
  · omega

/-- An exchange into the preceding prefix forces a remaining gap. -/
theorem target (i t before a : Nat)
    (repair : before ≤ a + (before - i - t))
    (swap : a < before) : t < before - i := by omega

/-- Extra contractions can cost at most their rank gain in outsider
wins. All later comparisons may be interpreted in the same order. -/
theorem release (M : Rank α) {A B : Mask α} (sub : Sub A B)
    (keep J : Mask α) (xs : List α)
    (fee : Nat) (paid : M.r B ≤ M.r A + fee)
    (last : M.r (pool A keep xs) ≤ M.r (pool B keep xs)) :
    tally (fun x t => J x ∧ pick M A keep x t) xs ≤
      tally (fun x t => J x ∧ pick M B keep x t) xs + fee := by
  have atMost : tally (fun x t => J x ∧ pick M A keep x t) xs +
        tally (pick M B keep) xs ≤
      tally (fun x t => J x ∧ pick M B keep x t) xs +
        tally (pick M A keep) xs := by
    clear last
    induction xs with
    | nil => simp [tally]
    | cons x t ih =>
      have down : pick M B keep x t → pick M A keep x t :=
        fun h => ⟨h.1, Rank.smaller (fun y hy => Or.imp (sub y) id hy) h.2⟩
      simp only [tally]
      grind
  have := total M A keep xs
  have := total M B keep xs
  omega

theorem votes (m j blueOnly redOnly damaged h cheap dear u v : Nat)
    (copies : m + redOnly = 2*j + blueOnly)
    (tail : damaged + blueOnly ≤ h)
    (all : cheap + dear = j)
    (forward : cheap ≤ u) (reverse : dear ≤ v + damaged) :
    m ≤ 2*(u+v+h) := by omega

end LinearMatroid.TailVotes
