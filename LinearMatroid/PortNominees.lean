import LinearMatroid.Cover
import LinearMatroid.ChangedPivots

/-! Deleting all exposed ports simultaneously bounds the number of
different nominees that are losers in the original matroid. -/
namespace LinearMatroid.PortNominees
open Classical
noncomputable section
variable {α : Type}

/-- A cocircuit minimum survives when all its cheaper competitors
are deleted. H is the hyperplane complementary to the cocircuit. -/
theorem nominate (M : Rank α) (H D : Mask α) (x : α) (t : List α)
    (escape : M.r H < M.r (add x H)) (kept : ¬ D x)
    (best : ∀ y ∈ t, ¬ H y → D y) :
    takeItem M (fun z => ¬ D z) x t := by
  refine ⟨kept, Rank.smaller ?_ escape⟩
  exact fun y h => Classical.byContradiction fun no => h.2 (best y h.1 no)

/-- The bound applies to all false nominees at once, regardless of
the number of different hyperplanes giving each nomination. -/
theorem falseCount (M : Rank α) (D F : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (falsePick : ∀ x t, x :: t <:+ xs → F x →
      takeItem M (fun z => ¬ D z) x t ∧ ¬takeItem M allItems x t) :
    sizeOfMask F xs ≤ sizeOfMask D xs := by
  have bound : sizeOfMask F xs + tally (takeItem M allItems) xs ≤
      sizeOfMask D xs + tally (takeItem M (fun z => ¬ D z)) xs := by
    clear full
    induction xs with
    | nil => simp [sizeOfMask,tally]
    | cons x t ih =>
      have h := falsePick x t (List.suffix_refl _)
      specialize ih (fun a s suf => falsePick a s (suf.trans (List.suffix_cons _ _)))
      have persist : ¬ D x → takeItem M allItems x t →
          takeItem M (fun z => ¬ D z) x t :=
        fun k => restrict_take (fun _ _ => trivial) k
      simp only [sizeOfMask,tally] at *
      grind
  rw [greedy_rank, greedy_rank] at bound
  have mono (ys : List α) : M.r (seen (fun z => ¬ D z) xs) ≤
      M.r (ChangedPivots.joinList (seen (fun z => ¬ D z) xs) ys) := by
    induction ys with
    | nil => simp [show ChangedPivots.joinList (seen (fun z => ¬ D z) xs) [] =
        seen (fun z => ¬ D z) xs by funext x; simp [ChangedPivots.joinList]]
    | cons y ys ih =>
      have eq : ChangedPivots.joinList (seen (fun z => ¬ D z) xs) (y::ys) =
          add y (ChangedPivots.joinList (seen (fun z => ¬ D z) xs) ys) := by
        funext z; simp [ChangedPivots.joinList,add]; grind
      rw [eq]
      exact Nat.le_trans ih (M.step _ _).1
  have h := mono xs
  rw [show ChangedPivots.joinList (seen (fun z => ¬ D z) xs) xs = seen allItems xs by
    funext x; simp [ChangedPivots.joinList,seen,full,allItems]] at h
  omega

/-- Representatives with no nominee cost one projected basis.
Small groups charge to distinct nominees. -/
theorem bill (g clean paid small ports missing d : Nat)
    (split : g ≤ clean + paid + small)
    (screen : clean ≤ ports)
    (groups : small ≤ (ports + missing) * d)
    (exposed : ports ≤ 2*missing) :
    g ≤ paid + (3*d+2)*missing := by
  have h := Nat.mul_le_mul_right d (show ports + missing ≤ 3*missing by omega)
  rw [Nat.mul_comm (3*missing) d, ← Nat.mul_assoc, Nat.mul_comm d 3] at h
  rw [Nat.add_mul]
  omega
end
end LinearMatroid.PortNominees
