import LinearMatroid.Nomination

/-! Transferring nominations across a common quotient. See PROXY_LOAD.md. -/
namespace LinearMatroid.ProxyLoad
open Classical
noncomputable section
variable {α : Type}

def lifts (Q M : Rank α) := ∀ (S : Mask α) (x : α),
  Q.r S < Q.r (add x S) → M.r S < M.r (add x S)

/-- Count false positives of any subset of the proxy's unsuspended winners.
The true and proxy bases need not have the same size. -/
theorem transfer (M N Q : Rank α) (qm : lifts Q M) (qn : lifts Q N)
    (A W : Mask α) (xs : List α)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → W x → takeItem N A x t) :
    tally (fun x t => W x ∧ ¬ takeItem M allItems x t) xs +
      Q.r (seen allItems xs) ≤ N.r (seen A xs) + sizeOfMask (fun x => ¬ A x) xs := by
  rw [← greedy_rank, ← greedy_rank]
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have win := wins x t ⟨[],rfl⟩
    specialize ih (fun y u h => wins y u (by
      obtain ⟨a,rfl⟩ := h
      exact ⟨x::a,rfl⟩))
    have localQ (h : takeItem Q allItems x t) : takeItem M allItems x t :=
      ⟨trivial,qm _ _ h.2⟩
    have survives (ha : A x) (h : takeItem Q allItems x t) : takeItem N A x t :=
      restrict_take (fun _ _ => trivial) ha
        (show takeItem N allItems x t from ⟨trivial,qn _ _ h.2⟩)
    simp only [sizeOfMask,tally] at ih ⊢
    grind

/-- No recursive volume is spent in the proxy. Use a larger penalty
to buy a noisy prediction directly, allowing initial suspensions. -/
theorem amplify (h w : Nat → Nat) (d budget : Nat)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 96*h j + budget) :
    w d ≤ 97^d * (96*h 0 + budget) := by
  have bound (i : Nat) (le : i ≤ d) :
      96*h i + budget ≤ 97^i * (96*h 0 + budget) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (97^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

theorem net (w h q errors gain : Nat)
    (transferBound : errors ≤ h + q)
    (score : gain + 96*(h+q) ≤ w) : gain + 96*errors ≤ w := by omega

end
end LinearMatroid.ProxyLoad
