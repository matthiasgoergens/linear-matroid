import LinearMatroid.LocalOrder

/-! Noisy antichain cutoff. A sample bit has probability 1/c,
represented by one marked face on a c-sided die. -/
namespace LinearMatroid.NoisyPacket

/-- Total number of inspected labels across all die strings of length n.
Stop at the r-th hit or at the end of the list. -/
def inspected (c : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 0
  | r+1, n+1 => c^(n+1) + inspected c r n + (c-1)*inspected c (r+1) n

theorem waiting (c : Nat) (pos : 0 < c) (r n : Nat) :
    inspected c r n ≤ c^n * (c*r) := by
  induction n generalizing r with
  | zero => simp [inspected]
  | succ n ih =>
    cases r with
    | zero => simp [inspected]
    | succ r =>
      rw [inspected]
      have a := ih r
      have b := Nat.mul_le_mul_left (c-1) (ih (r+1))
      have split : c^(n+1) * (c*(r+1)) =
          c^(n+1) + c^n*(c*r) + (c-1)*(c^n*(c*(r+1))) := by
        have e : c^(n+1) + c^n*(c*r) = c^n*(c*(r+1)) := by
          rw [Nat.pow_succ, Nat.mul_succ c r, Nat.mul_add, Nat.add_comm]
        rw [e, Nat.pow_succ, Nat.mul_comm (c^n) c, Nat.mul_assoc,
            Nat.add_comm _ ((c-1)*_), ← Nat.succ_mul, show (c-1).succ = c by omega]
      omega

/-- On the interval of disagreement between the empirical prefix
and the comparison prefix, clean sampled labels cannot outnumber
the sampled exceptions. -/
theorem fit (common clean dirty d : Nat) (optimal : common + clean ≤ common + dirty)
    (subset : dirty ≤ d) : clean ≤ d := by omega

/-- If a nonempty stretch overshoots the comparison prefix, at least
one sampled label there must be exceptional. Conditional on the dirty
coins, bound the clean overshoot by waiting for d+1 clean hits. -/
theorem overshoot (c : Nat) (pos : 0 < c) (n d total : Nat)
    (none : d = 0 → total = 0)
    (stop : total ≤ inspected c (d+1) n) :
    total ≤ c^n * (2*(c*d)) := by
  by_cases h : d = 0
  · simp [none h]
  have a := waiting c pos (d+1) n
  have b := Nat.mul_le_mul_left c (show d+1 ≤ 2*d by omega)
  rw [Nat.mul_left_comm] at b
  exact Nat.le_trans stop (Nat.le_trans a (Nat.mul_le_mul_left _ b))

/-- Compare the provisional full answer to a fixed packet-prefix
vector. Corrections of old errors can move an error to the remaining
minor, but only fresh errors can increase the potential. -/
theorem transfer (old next fixed oldTail newTail stale fresh : Nat)
    (before : old = fixed + oldTail + stale)
    (after : next = fixed + newTail + fresh)
    (sensitivity : newTail ≤ oldTail + stale + fresh) :
    next ≤ old + 2*fresh := by omega

/-- Total potential over a finite family of coin histories. Each
round branches into equally likely histories, padded if needed. -/
inductive History (e : Nat) : Nat → Nat → Nat → Prop where
  | start : History e 0 1 e
  | step {i paths total next fresh} (branches : Nat)
      (prev : History e i paths total)
      (fitBound : fresh ≤ 2*(branches*total))
      (move : next ≤ branches*total + 2*fresh) :
      History e (i+1) (branches*paths) next

theorem growth {e i paths total : Nat} (h : History e i paths total) :
    total ≤ paths*(5^i*e) := by
  induction h with
  | start => simp
  | @step i paths total next fresh b prev fitBound move ih =>
    have t := Nat.mul_le_mul_left b ih
    rw [← Nat.mul_assoc b paths] at t
    rw [Nat.pow_succ, Nat.mul_comm (5^i) 5, Nat.mul_assoc 5,
        Nat.mul_left_comm (b*paths) 5]
    omega


open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- Toggle a retired label from deleted to contracted. Among live
labels only losses are possible, and at most one decision changes. -/
theorem sensitivity (M : Rank α) (C A : Mask α) (x : α) (xs : List α) :
    tally (fun y t => ¬ (pick M C A y t ↔ pick M (add x C) A y t)) xs ≤ 1 := by
  have count (ys : List α) :
      tally (fun y t => ¬ (pick M C A y t ↔ pick M (add x C) A y t)) ys +
        tally (pick M (add x C) A) ys = tally (pick M C A) ys := by
    induction ys with
    | nil => rfl
    | cons y t ih =>
      have imp : pick M (add x C) A y t → pick M C A y t :=
        fun h => ⟨h.1, Rank.smaller (fun _ p => Or.imp Or.inr id p) h.2⟩
      simp only [tally]
      by_cases a : pick M C A y t <;> by_cases b : pick M (add x C) A y t <;>
        simp [a,b] at imp ⊢ <;> omega
  have a := total M C A xs
  have b := total M (add x C) A xs
  rw [show pool (add x C) A xs = add x (pool C A xs) by
    funext z; simp [pool,add,or_assoc]] at b
  have := count xs
  have := M.step x C
  have := M.step x (pool C A xs)
  omega

end
end LinearMatroid.NoisyPacket
