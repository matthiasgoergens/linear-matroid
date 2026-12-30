import LinearMatroid.TargetSponsor
import LinearMatroid.RankBand

/-! Structural releases. A is a hidden part of the sample, H completes
it from the rows, C contains the competitors, U and V split the rows. -/
namespace LinearMatroid.PivotCut
open Classical LocalOrder PairCert
noncomputable section
variable {α : Type}

def join (A B : Mask α) : Mask α := fun x => A x ∨ B x

theorem bound (M : Rank α) (E : Ground α) (C D : Mask α) :
    M.r C + tally (pick M C D) E.xs = M.r (join C D) := by
  rw [total]
  congr 1
  funext x
  simp [pool,seen,E.full,join]

theorem cut (M : Rank α) (E : Ground α) (A H C U V : Mask α)
    (cover : Sub H (join U V))
    (free : M.r (join A H) = M.r A + card E H)
    (ind : M.r H = card E H) :
    tally (pick M H C) E.xs + M.r A + M.r H ≤
      M.r (join A U) + M.r (join C V) := by
  have h := bound M E H C
  have u := bound M E A (fun x => H x ∧ U x)
  have v := bound M E (join C V) H
  have sub : Sub (join H C) (join (join C V) H) :=
    fun _ p => p.elim Or.inr (fun c => Or.inl (Or.inl c))
  have le := RankBand.mono M E.xs E.full sub
  have all := bound M E A H
  have sum (xs : List α) : tally (pick M (join C V) H) xs +
      tally (pick M A H) xs ≤ tally (pick M A (fun y => H y ∧ U y)) xs + sizeOfMask H xs := by
    induction xs with
    | nil => simp [sizeOfMask,tally]
    | cons x xs ih =>
      have one (p : pick M (join C V) H x xs) : U x := by
        apply (cover x p.1).resolve_right
        intro vx
        have eq : add x (pool (join C V) H xs) = pool (join C V) H xs := by
          funext y
          by_cases e : y = x
          · subst y; simp [add,pool,join,vx]
          simp [add,e]
        have := p.2
        rw [eq] at this
        omega
      have both (p : pick M (join C V) H x xs) (q : pick M A H x xs) :
          pick M A (fun y => H y ∧ U y) x xs := by
        exact ⟨⟨p.1,one p⟩,Rank.smaller (fun _ a => Or.imp_right (fun b => ⟨b.1,b.2.1⟩) a) q.2⟩
      unfold sizeOfMask at *
      simp only [tally]
      have := fun p : pick M A H x xs => p.1
      have := fun p : pick M (join C V) H x xs => p.1
      grind
  have := sum E.xs
  have lu := RankBand.mono M E.xs E.full (show Sub (join A (fun x => H x ∧ U x)) (join A U) from fun _ p => Or.imp_right And.right p)
  unfold card at *
  omega

end
end LinearMatroid.PivotCut
