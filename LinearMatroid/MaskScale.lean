import LinearMatroid.MaskEntropy

/-! A skipped component discloses no subset. The two flags at each
position say whether to skip and whether a pure prediction was wrong. -/
namespace LinearMatroid.MaskScale

abbrev History := List (Option Bool)
abbrev Guess := History → Bool

def encode (g : Guess) (p : History) : History → List (Bool × Bool)
  | [] => []
  | none :: xs => (true,false) :: encode g (none::p) xs
  | some x :: xs => (false, x != g p) :: encode g (some x::p) xs

def decode (g : Guess) (p : History) : List (Bool × Bool) → History
  | [] => []
  | (skip,err) :: xs =>
    let x := if skip then none else some (err != g p)
    x :: decode g (x::p) xs

theorem replay (g : Guess) (p xs : History) :
    decode g p (encode g p xs) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [encode,decode,ih]
    | some x =>
      have h : ((x != g p) != g p) = x := by cases x <;> cases g p <;> rfl
      simp only [encode,decode,Bool.false_eq_true,ite_false,h,ih]

def cheaper (v : History → Rat) (p : History) :=
  decide (v (some true::p) ≤ v (some false::p))

/-- Only the second flag costs potential. -/
theorem forecast (v : History → Rat) (p xs : History)
    (ok : ∀ q, q.length < p.length + xs.length →
      v (none::q) = v q ∧ v q ≤ v (some true::q) ∧ v q ≤ v (some false::q) ∧
      1 ≤ 4*((v (some true::q)-v q)+(v (some false::q)-v q))) :
    MaskEntropy.errors ((encode (cheaper v) p xs).map Prod.snd) ≤
      8*(v (xs.reverse ++ p)-v p) := by
  induction xs generalizing p with
  | nil => simp [encode,MaskEntropy.errors]; grind
  | cons x xs ih =>
    have a := ok p (by simp)
    specialize ih (x::p) (fun q h => ok q (by simp only [List.length_cons] at *; omega))
    cases x with
    | none =>
      simp only [encode,List.map_cons,MaskEntropy.errors,List.reverse_cons,
        List.append_assoc,List.singleton_append,Bool.false_eq_true,ite_false] at *
      grind
    | some x =>
      have one : (if x != cheaper v p then (1 : Rat) else 0) ≤
          8*(v (some x::p)-v p) := by
        cases x <;> simp [cheaper] <;> split <;> grind
      simp only [encode,List.map_cons,MaskEntropy.errors,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      grind

/-- Use one budget for predicted bits and residual displacement. -/
theorem defer (m u localErr shift child : Rat)
    (small : 128*localErr ≤ u) (fixing : shift ≤ localErr)
    (recursion : 64*child ≤ m-u) :
    64*(localErr + shift + child) ≤ m := by grind

/-- Scalar loss after minimax, with comparisons already normalised.
The four-corner bound is used at sampling rate 1/4. -/
theorem fresh (cost errors n live : Rat) (hc : 0 ≤ cost) (he : 0 ≤ errors)
    (game : cost + 64*errors ≤ 2*n)
    (square : 2*live ≤ n + 16*errors) :
    cost ≤ 2*n ∧ 32*errors ≤ n ∧ 4*live ≤ 3*n := by grind

end LinearMatroid.MaskScale
