import LinearMatroid.SummandDistance

/-! Recover independent pairs in time bins after moving guards. -/
namespace LinearMatroid.FrontierCubes
open SummandDistance
variable {α ι : Type}

/-- Reference M and moved N are obtained from D by inserting
earlier guards. Their rank losses are monotone. -/
theorem rescue (f : α → ι) (M N D : Rank α)
    (xs : List α) (full : ∀ x, x ∈ xs) (s : List ι) (nd : s.Nodup)
    (direct : ∀ i X A, patch f i X → away f A i →
      M.r (cup A X) = M.r A + M.r X)
    (left : ∀ X Y, Sub X Y → D.r X + M.r Y ≤ D.r Y + M.r X)
    (right : ∀ X Y, Sub X Y → D.r X + N.r Y ≤ D.r Y + N.r X)
    (d : Nat) (pay : 2 * D.r (fun _ => True) ≤
      M.r (fun _ => True) + N.r (fun _ => True) + d) :
    ∃ (r : List ι) (C : Mask α), r.Sublist s ∧ s.length ≤ r.length + 2*d ∧
      Sub C (onList f s) ∧ (∀ i ∈ r, away f C i) ∧
      ∀ X, Sub X (onList f r) → N.r (cup C X) = N.r C + M.r X := by
  apply recover f M N xs full s nd direct d
  intro A B
  have a := left A (fun _ => True) (fun _ _ => trivial)
  have b := right B (fun _ => True) (fun _ _ => trivial)
  have c := left (fun _ => False) B (fun _ h => h.elim)
  have g := right (fun _ => False) A (fun _ h => h.elim)
  rw [D.zero,M.zero] at c
  rw [D.zero,N.zero] at g
  omega

/-- Each bin gives a frontier witness and the witnesses concatenate. -/
theorem total (bins : List ι) (input saved loss : ι → Nat)
    (n guards discarded marked K A : Nat)
    (live : n ≤ 4*((bins.map input).sum + guards + discarded + marked))
    (localPay : ∀ i ∈ bins, input i ≤ saved i + 2 * loss i)
    (damage : (bins.map loss).sum ≤ 2*guards)
    (front : ∀ i ∈ bins, saved i ≤ K)
    (pack : (bins.map saved).sum ≤ A) :
    n ≤ 4 * (min A (bins.length*K) + 5*guards + discarded + marked) := by
  have all (l : List ι) (sub : l ⊆ bins) :
      (l.map input).sum ≤ (l.map saved).sum + 2*(l.map loss).sum ∧
      (l.map saved).sum ≤ l.length*K := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := localPay i (sub (.head _))
      have := front i (sub (.head _))
      obtain ⟨h,g⟩ := ih (fun _ m => sub (.tail _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  obtain ⟨h,g⟩ := all bins (fun _ m => m)
  omega
end LinearMatroid.FrontierCubes
