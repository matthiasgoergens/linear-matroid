import LinearMatroid.NoisyCore
import LinearMatroid.Posterior
import LinearMatroid.BatchSpill

/-! Local charges for a worst prior under a price per comparison. -/
namespace LinearMatroid.LocalRecord
open Classical LocalOrder Freeze Posterior
noncomputable section
variable {α : Type}

def hits (M : Rank α) (A : Mask α) :=
  tally (fun x t => A x ∧ takeItem M allItems x t)

/-- Every true winner lost on a slice can be charged at its lower end.
The number of new winners is bounded by slack at the upper end. -/
theorem slice (M : Rank α) (P X : Mask α) (apart : ∀ x, X x → ¬P x)
    (xs : List α) (full : ∀ x, x ∈ xs) :
    let H := pick M P X
    let G := takeItem M allItems
    tally (fun x t => X x ∧ G x t ∧ ¬H x t) xs + hits M P xs ≤ M.r P ∧
    tally (fun x t => H x t ∧ ¬G x t) xs + hits M (join P X) xs ≤ M.r (join P X) := by
  let H := pick M P X
  let G := takeItem M allItems
  let L := takeItem M (join P X)
  have a := greedy_rank M (join P X) xs
  rw [show seen (join P X) xs = join P X by funext y; simp [seen,full]] at a
  have b := total M P X xs
  rw [show pool P X xs = join P X by funext y; simp [pool,seen,join,full]] at b
  have cnt (ys : List α) :
      tally (fun x t => X x ∧ G x t ∧ ¬H x t) ys + hits M P ys + tally H ys ≤
        tally L ys ∧
      tally (fun x t => H x t ∧ ¬G x t) ys + hits M (join P X) ys ≤ tally L ys := by
    induction ys with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons x t ih =>
      have sub (h : H x t) : L x t := by
        refine ⟨Or.inr h.1, Rank.smaller ?_ h.2⟩
        rintro y ⟨mem,p|q⟩
        · exact Or.inl p
        · exact Or.inr ⟨mem,q⟩
      have old (h : join P X x) (g : G x t) : L x t :=
        restrict_take (fun _ _ => trivial) h g
      have live (h : H x t) : X x := h.1
      have := apart x
      simp only [tally,hits,join,G] at ih old ⊢
      grind
  have h := cnt xs
  change tally L xs = _ at a
  change _ + tally H xs = _ at b
  change _ + hits M P xs ≤ _ ∧ _ + hits M (join P X) xs ≤ _
  dsimp only [H,G] at h
  dsimp only [H] at b
  omega

/-- An arbitrary pair of nearly tight sets controls both ends of
the interval between their intersection and union. -/
theorem uncross (M : Rank α) (A B : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    let I : Mask α := fun x => A x ∧ B x
    M.r I + M.r (join A B) + hits M A xs + hits M B xs ≤
      M.r A + M.r B + hits M I xs + hits M (join A B) xs := by
  let I : Mask α := fun x => A x ∧ B x
  have h := dr M xs full (A := I) (B := A) (fun _ p => p.1) B
  rw [show join I B = B by funext y; simp [join,I]] at h
  have eq (ys : List α) :
      hits M A ys + hits M B ys = hits M I ys + hits M (join A B) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      simp only [hits,tally,join,I] at *
      grind
  have := eq xs
  change M.r I + _ + _ + _ ≤ _ + _ + hits M I xs + _
  omega

end

theorem varChange (p q e : Rat) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (q0 : 0 ≤ q) (_q1 : q ≤ 1) (l : p-q ≤ e) (r : q-p ≤ e) :
    var q ≤ var p + e := by
  unfold var
  by_cases h : p ≤ q
  · have := Rat.mul_nonneg (show 0 ≤ q-p by grind) (show 0 ≤ q+p by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ p-q by grind) (show 0 ≤ 2-q-p by grind)
    grind

/-- All quantities other than rate are totals, possibly in expectation.
Use an arbitrary list of children of total size m. The shortfall records
the difference between their record allowance and actual value. -/
theorem charge (n m rate value child variance childVar paid loss spill moved removed gap : Rat)
    (record : value = rate*n + variance/1000)
    (run : value ≤ paid + loss + child)
    (cap : child + gap ≤ rate*m + childVar/1000)
    (stability : childVar + moved + removed ≤ variance + spill) :
    rate*(n-m) + gap + (moved+removed)/1000 ≤ paid + loss + spill/1000 := by
  grind

theorem smallSlice (size rate cost slack loss spill : Rat)
    (large : 1735/10000 ≤ rate) (pos : 0 ≤ size)
    (rank : loss ≤ slack) (force : spill ≤ loss)
    (bound : rate*size ≤ cost + loss + spill + spill/1000) :
    1735/10000*size ≤ cost + 2001/1000*slack := by
  have := Rat.mul_nonneg (show 0 ≤ rate-1735/10000 by grind) pos
  grind

/-- Posterior variance loss for one bit across a finite experiment.
Each pair is a branch probability and a posterior membership probability. -/
def avg (xs : List (Rat × Rat)) (f : Rat → Rat) :=
  (xs.map fun x => x.1 * f x.2).sum

theorem meanDrift (xs : List (Rat × Rat)) (p : Rat)
    (prob : avg xs (fun _ => 1) = 1) (mean : avg xs id = p) :
    avg xs var + avg xs (fun q => (q-p)*(q-p)) = var p := by
  have aux (ys : List (Rat × Rat)) :
      avg ys var + avg ys (fun q => (q-p)*(q-p)) =
      avg ys (fun _ => 1) * var p +
        (1-2*p)*(avg ys id - avg ys (fun _ => 1)*p) := by
    induction ys with
    | nil => simp [avg]; grind
    | cons a ys ih =>
      have := drift a.1 p a.2
      simp only [avg, List.map_cons, List.sum_cons, id] at *
      grind
  rw [aux,prob,mean]
  grind

/-- Solving a small slice and guessing only its rejections. -/
theorem expansion (rate size rank cost slack wrong spill : Rat)
    (large : 1735/10000 ≤ rate) (pos : rank ≤ size)
    (few : wrong ≤ slack) (force : spill ≤ wrong)
    (bound : rate*(size-rank) ≤ cost + wrong + spill + spill/1000) :
    1735/10000*(size-rank) ≤ cost + 2001/1000*slack :=
  smallSlice _ _ _ _ _ _ large (by grind) few force bound

/-- Difference of two arbitrary sets, using the intersection as lower cut. -/
theorem separated (m cost a b lower upper : Rat)
    (uncrossed : lower + upper ≤ a + b)
    (price : 1735/10000*m ≤ cost + 2001/1000*(lower+upper)) :
    1735/10000*m ≤ cost + 2001/1000*(a+b) := by grind

/-- Even a single bit is subject to the same charge. -/
theorem marginal (rate b spill : Rat)
    (large : 1735/10000 ≤ rate) (one : spill ≤ b)
    (bound : rate ≤ b + spill + spill/1000) : 867/10000 ≤ b := by grind

end LinearMatroid.LocalRecord
