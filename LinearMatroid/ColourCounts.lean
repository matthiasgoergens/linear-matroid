import LinearMatroid.CrossRelease

/-! Three-row coverage, subsampled multiplicities and the size recurrence
for stopping square repair at paid leaves. See COLOUR_COUNTS.md. -/
namespace LinearMatroid.ColourCounts
open Rat LocalOrder SharedSample CrossRelease

theorem cover {α ι : Type} [Inhabited ι] (colour : α → ι)
    (M : Rank α) (B : Mask α) (x : α) (tail J : List α)
    (len : J.length ≤ 3) (win : wins M B x tail (fun y => y ∈ J)) :
    ∃ i : ι, ∃ K : List α, K.length ≤ 2 ∧
      wins M B x tail (fun y => colour y = i ∨ y ∈ K) := by
  cases J with
  | nil => exact ⟨default, [], by simp, mono M B x tail (fun _ h => Or.inr h) win⟩
  | cons a l =>
    simp only [List.length_cons] at len
    refine ⟨colour a,l,by omega,mono M B x tail ?_ win⟩
    intro y h
    exact (List.mem_cons.mp h).imp_left (congrArg colour)

/-- Expectation over c independent winning rows. L is the reciprocal
sampling probability. The state is the signed estimation error. -/
def avg (L : Rat) (g : Rat → Rat) : Nat → Rat → Rat
  | 0, e => g e
  | c+1, e => (avg L g c (e+L-1) + (L-1)*avg L g c (e-1))/L

theorem second (L : Rat) (pos : 1 ≤ L) (c : Nat) (e : Rat) :
    avg L (fun z => z*z) c e = e*e + c*(L-1) := by
  induction c generalizing e with
  | zero => simp [avg]; grind
  | succ c ih =>
    rw [avg,ih,ih]
    have h : 0 < L := by grind
    have z : L ≠ 0 := by grind
    generalize eq : (e+L-1)*(e+L-1) + ↑c*(L-1) + (L-1)*((e-1)*(e-1)+↑c*(L-1)) = a
    have := Rat.div_mul_cancel (a:=a) z
    grind

private theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h|h
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg h h
  grind

theorem envelope (L u : Rat) (pos : 1 ≤ L) (c : Nat) (e : Rat) :
    2*u*avg L (fun z => max z (-z)) c e ≤
      u*u + avg L (fun z => z*z) c e := by
  induction c generalizing e with
  | zero =>
    simp only [avg]
    rcases Rat.le_total (a:=e) (b:=-e) with h|h
    · have hmax : max e (-e) = -e := by grind
      rw [hmax]
      have := sq (u+e)
      grind
    · have hmax : max e (-e) = e := by grind
      rw [hmax]
      have := sq (u-e)
      grind
  | succ c ih =>
    have a := ih (e+L-1)
    have b := Rat.mul_le_mul_of_nonneg_left (ih (e-1)) (show 0 ≤ L-1 by grind)
    simp only [avg]
    have h : 0 < L := by grind
    have z : L ≠ 0 := by grind
    apply Rat.le_of_mul_le_mul_right _ h
    rw [Rat.add_mul, Rat.mul_assoc, Rat.div_mul_cancel z,
      Rat.div_mul_cancel z]
    grind

theorem price (L u : Rat) (pos : 1 ≤ L) (c : Nat) :
    2*u*avg L (fun z => max z (-z)) c 0 ≤
      (if c = 0 then 0 else u*u) + c*(L-1) := by
  by_cases z : c = 0
  · simp [z,avg]; grind
  have h := envelope L u pos c 0
  rw [second L pos] at h
  simp [z]; grind

/-- Expected total leaf volume. D doubles its logarithm per level.
The one-step size hypothesis is cleared of the sampling denominator. -/
theorem step (D n k size err A cost : Rat) (pos : 1 ≤ D) (nonneg : 0 ≤ A)
    (ns : 0 ≤ n) (sz : 2*D*size ≤ n + 16*D*D*k) (mistakes : err ≤ 2*k)
    (child : D*cost ≤ 2*size + D*A*err) :
    (D*D)*cost ≤ 2*n + (D*D)*(16+2*A)*k := by
  have z : 0 ≤ D := by grind
  have h := Rat.mul_le_mul_of_nonneg_left child z
  have g := Rat.mul_le_mul_of_nonneg_left mistakes
    (Rat.mul_nonneg (Rat.mul_nonneg z z) nonneg)
  grind

/-- Generate the colours even on a training stop. w counts distinct
colour winners, misses count occurrences outside the training pool. -/
theorem stopped (w pool misses cap : Nat) (covering : w ≤ pool + misses) :
    (if pool ≤ cap then w else 0) ≤ cap + misses := by
  split <;> omega

/-- Conditional on the training and colours, each covered label
contributes at least the probability of buying the second stage. -/
theorem progress (pool target full cap p : Rat)
    (lo : 0 ≤ p) (hi : p ≤ 1) (np : 0 ≤ pool)
    (small : p*target ≤ cap) (all : target ≤ full) :
    p*target ≤ if pool ≤ cap then (1-p)*pool + p*full else pool := by
  have := Rat.mul_le_mul_of_nonneg_left all lo
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) np
  split <;> grind

end LinearMatroid.ColourCounts
