import LinearMatroid.RankProfile

/-! A cutoff sweep for arbitrary shifts. Lists are cheapest first.
The score counts greedy winners in the low set. -/
namespace LinearMatroid.WindowSweep
open Classical
noncomputable section
variable {α : Type}

def step (M : Rank α) (L S : Mask α) (x : α) :=
  if L x then M.r (add x S) - M.r S else 0

def score (M : Rank α) (L : Mask α) : Mask α → List α → Nat
| _, [] => 0
| S, x::xs => step M L S x + score M L (add x S) xs

def extend : Mask α → List α → Mask α
| S, [] => S
| S, x::xs => extend (add x S) xs

def square (M : Rank α) (S : Mask α) (x y : α) :=
  M.r S + M.r (add x (add y S)) < M.r (add x S) + M.r (add y S)

/-- A parallel pair at D still contributes at any intermediate
prefix S, provided x remains live at the far end F. -/
theorem persists (M : Rank α) (D S F : Mask α) (x y : α)
    (lo : Sub D S) (hi : Sub S F) (parallel : square M D x y)
    (live : M.r F < M.r (add x F)) : square M S x y := by
  have comm : add y (add x D) = add x (add y D) := by
    funext z; simp [add,or_left_comm]
  have := M.step x D
  have := M.step y D
  have := M.step y (add x D)
  have := M.step x (add y D)
  unfold square at *
  have a := M.diminish x (add y D) (add y S) (fun z h => h.imp_right (lo z))
  have b := Rank.smaller hi live
  have e := congrArg M.r comm
  have := M.step x (add y S)
  omega

/-- All swaps move a low item left or a high item right. A marked
swap is low against high at a strict rank square. -/
theorem adjacent (M : Rank α) (L S : Mask α) (pre post : List α)
    (x y : α) (ok : L x ∨ ¬ L y) (c : Nat) (unit : c ≤ 1)
    (mark : c = 1 → L x ∧ ¬ L y ∧ square M (extend S pre) x y) :
    score M L S (pre ++ y::x::post) + c ≤ score M L S (pre ++ x::y::post) := by
  induction pre generalizing S with
  | cons z zs ih =>
    simp only [List.cons_append,score]
    have := ih (add z S) mark
    omega
  | nil =>
    have eq : add y (add x S) = add x (add y S) := by
      funext z; simp [add,or_left_comm]
    have := M.step x S
    have := M.step y S
    have := M.step x (add y S)
    have h := M.step y (add x S)
    rw [eq] at h
    have := M.diminish x S (add y S) (fun _ u => Or.inr u)
    simp only [List.nil_append,score,step,eq]
    simp only [square,extend] at mark
    by_cases a : L x <;> by_cases b : L y <;> simp [a,b] at * <;> omega

/-- Accumulate all marked swaps along an arbitrary legal sweep. -/
inductive Sweep (M : Rank α) (L S : Mask α) : List α → List α → Nat → Prop
| stop (xs) : Sweep M L S xs xs 0
| move (pre post final : List α) (x y : α) (c k : Nat)
    (ok : L x ∨ ¬ L y) (unit : c ≤ 1)
    (mark : c = 1 → L x ∧ ¬ L y ∧ square M (extend S pre) x y)
    (rest : Sweep M L S (pre ++ x::y::post) final k) :
    Sweep M L S (pre ++ y::x::post) final (c+k)

theorem budget (M : Rank α) (L S : Mask α) (xs ys : List α) (k : Nat)
    (path : Sweep M L S xs ys k) :
    score M L S xs + k ≤ score M L S ys := by
  induction path with
  | stop => simp
  | move pre post final x y c k ok unit mark rest ih =>
    have := adjacent M L S pre post x y ok c unit mark
    omega

theorem tangent (q l : Rat) (hq : 0 ≤ q) (hl : 0 ≤ l) :
    q*q*q + 3*q*q*(l-q) ≤ l*l*l := by
  have sq : 0 ≤ (l-q)*(l-q) := by
    by_cases h : q ≤ l
    · have := show 0 ≤ l-q by grind
      exact Rat.mul_nonneg this this
    · have := show 0 ≤ q-l by grind
      have := Rat.mul_nonneg this this
      grind
  have := Rat.mul_nonneg sq (show 0 ≤ l+2*q by grind)
  grind

theorem law_gap (before after calibrated offset actual charge : Rat)
    (coupled : actual = after - before)
    (shift : charge ≤ 12*((after-offset)-(calibrated-offset))) :
    charge ≤ 12*((before-calibrated)+actual) := by grind

end
end LinearMatroid.WindowSweep
