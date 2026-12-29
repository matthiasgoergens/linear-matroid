import LinearMatroid.PaidBox

namespace LinearMatroid.FourReferences
open Classical LocalOrder LocalRecord
noncomputable section
variable {α : Type}

/-- Either exterior of a removed interval pays exactly the slack
of the corresponding endpoint, on each order separately. -/
theorem exterior (M : Rank α) (A : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    let B : Mask α := fun x => ¬ A x
    let G := takeItem M allItems
    tally (fun x t => A x ∧ ¬(G x t ↔ upper M A x t)) xs + hits M A xs = M.r A ∧
    tally (fun x t => B x ∧ ¬(G x t ↔ lower M B x t)) xs + hits M A xs = M.r A := by
  let B : Mask α := fun x => ¬ A x
  let G := takeItem M allItems
  have hi := greedy_rank M A xs
  have lo := total M (fun x => ¬ B x) B xs
  have g := greedy_rank M allItems xs
  rw [show seen A xs = A by funext x; simp [seen,full]] at hi
  rw [show seen allItems xs = allItems by funext x; simp [seen,full]] at g
  rw [show (fun x => ¬ B x) = A by funext x; simp [B],
      show pool A B xs = allItems by funext x; simp [pool,seen,B,full,allItems]; exact em (A x)] at lo
  have eq (ys : List α) :
      tally (fun x t => A x ∧ ¬(G x t ↔ upper M A x t)) ys + hits M A ys =
        tally (upper M A) ys ∧
      tally (fun x t => B x ∧ ¬(G x t ↔ lower M B x t)) ys + hits M A ys +
        tally (lower M B) ys = tally G ys := by
    induction ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons x t ih =>
      have h : upper M A x t → A x := fun w => w.1
      have l : lower M B x t → B x := fun w => w.1
      have a : A x → G x t → upper M A x t := fun v => (sandwich M A x t v).2
      have b : B x → lower M B x t → G x t := fun v => (sandwich M B x t v).1
      simp only [tally,hits,B] at *
      grind
  have lowerEq : lower M B = pick M A B := by
    unfold lower
    rw [show (fun x => ¬ B x) = A by funext x; simp [B]]
  change M.r A + tally (pick M A B) xs = _ at lo
  rw [← lowerEq] at lo
  exact ⟨(eq xs).1.trans hi, Nat.add_right_cancel ((eq xs).2.trans (g.trans lo.symm))⟩
end

/-- Guess zero on the interval and pay for both exteriors. -/
theorem cancel (m b h s t d η fee : Rat) (pos : 0 ≤ η) (hits : 0 ≤ h)
    (gap : t + h = b + s) (charge : d*m ≤ fee + h + (1+η)*(s+t)) :
    d*m ≤ fee + (1+η)*(b+2*s) := by
  have := Rat.mul_nonneg pos hits
  have := congrArg (fun x => η*x) gap
  grind

theorem hard (m b s fee : Rat) (size : 0 ≤ m)
    (h : 29/100*m ≤ fee + (1+1/1000)*(b+2*s)) (pos : 0 ≤ fee) :
    251/1000*m ≤ b+2*s+fee := by grind

theorem easy (m b tax fee : Rat) (size : 0 ≤ m)
    (h : (1/2+1/128-fee)*m ≤ 2*(1+1/256)*b+tax)
    (low : fee ≤ 1/512) (pos : 0 ≤ tax) :
    251/1000*m ≤ b+tax := by
  have := Rat.mul_le_mul_of_nonneg_right low size
  grind

end LinearMatroid.FourReferences
