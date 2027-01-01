import LinearMatroid.IdealRivals
import LinearMatroid.Freeze

/-! Fixing the cover to one answer instead of extending the core partition. -/
namespace LinearMatroid.CoreRivals
open Classical LocalOrder
variable {α : Type}
noncomputable section

/-- In an arbitrary scan, freezing C in and deleting outside A costs
at most rank(C) plus the original winners of interest excluded from A. -/
theorem retain (M : Rank α) (A C Y : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) :
    tally (fun x t => Y x ∧ takeItem M allItems x t) xs ≤
      M.r C + sizeOfMask (fun x => Y x ∧ ¬ A x) xs +
        tally (fun x t => Y x ∧ pick M C A x t) xs := by
  have aux (l : List α) :
      tally (fun x t => Y x ∧ takeItem M allItems x t) l +
        tally (pick M C allItems) l ≤
      tally (takeItem M allItems) l + sizeOfMask (fun x => Y x ∧ ¬ A x) l +
        tally (fun x t => Y x ∧ pick M C A x t) l := by
    induction l with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have a (p : pick M C allItems x t) : takeItem M allItems x t :=
        ⟨trivial,Rank.smaller (fun _ h => Or.inr h) p.2⟩
      have b (p : pick M C allItems x t) (h : A x) : pick M C A x t :=
        ⟨h,Rank.smaller (fun _ z => Or.imp id (fun u => ⟨u.1,trivial⟩) z) p.2⟩
      simp only [sizeOfMask,tally] at ih ⊢
      grind
  have h := aux xs
  have a := total M C allItems xs
  rw [show pool C allItems xs = seen allItems xs by
    funext y; simp [pool,seen,full,allItems], ← greedy_rank] at a
  omega

/-- The new disagreement count d' includes u reversed labels.
Both a new common winner and a new common loser cost one bit change,
while a reversed label costs two. -/
theorem discard (d d' u move common : Nat)
    (size : 2*d = 2*d' + common)
    (errors : 2*move = common + 2*u) :
    d + u = d' + move := by omega

/-- Two local predictions have the same count on the second shore.
The first answer contains no labels from that shore. -/
theorem residual (d d' u move b inZ outZ second predicted K : Nat)
    (charge : d + u = d' + move)
    (cover : inZ + outZ ≤ b + u)
    (kept : d' ≤ inZ + outZ + second)
    (left : predicted ≤ K) (right : second ≤ predicted + K) :
    d ≤ b + move + 2*K := by omega

/-- Units are chosen so slack = L S / t and w = t/(16 L). -/
theorem threshold (d b move K slack : Rat)
    (res : d ≤ b + move + 2*K) (grid : move ≤ 16*slack)
    (transport : K/4 ≤ 2*slack + K/8) :
    d ≤ b + 48*slack := by grind

end
end LinearMatroid.CoreRivals
