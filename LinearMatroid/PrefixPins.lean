import LinearMatroid.CoreThinning

/-! One-sided recovery from positive examples of a low-slack prefix.
Use integer-scaled density slack and rational sampling credits. -/
namespace LinearMatroid.PrefixPins
open Classical Freeze CoreThinning
noncomputable section
variable {α : Type}

def slack (M : Rank α) (xs : List α) (d r : Nat) (A : Mask α) :=
  d*M.r A - r*sizeOfMask A xs

theorem lattice (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (d r : Nat) (floor : ∀ A, r*sizeOfMask A xs ≤ d*M.r A) (A B : Mask α) :
    slack M xs d r (join A B) + slack M xs d r (meet A B) ≤
    slack M xs d r A + slack M xs d r B := by
  have counts (ys : List α) :
      sizeOfMask (join A B) ys + sizeOfMask (meet A B) ys =
      sizeOfMask A ys + sizeOfMask B ys := by
    unfold sizeOfMask join meet
    induction ys with
    | nil => simp [tally]
    | cons i ys ih =>
      by_cases a : A i <;> by_cases b : B i <;>
        simp [tally,a,b] at ih ⊢ <;> omega
  have h := Nat.mul_le_mul_left d (Posterior.rankSubmod M xs full A B)
  have e := congrArg (r * ·) (counts xs)
  rw [Nat.mul_add,Nat.mul_add] at e h
  have u := floor (join A B)
  have v := floor (meet A B)
  unfold slack
  unfold meet at *
  omega

def unionList (l : List (Mask α)) : Mask α := fun i => ∃ A ∈ l, A i

theorem unionCharge (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (d r : Nat) (floor : ∀ A, r*sizeOfMask A xs ≤ d*M.r A)
    (l : List (Mask α)) :
    slack M xs d r (unionList l) ≤ (l.map (slack M xs d r)).sum := by
  induction l with
  | nil =>
    rw [show unionList ([] : List (Mask α)) = (fun _ => False) by funext i; simp [unionList]]
    simp [slack,M.zero]
  | cons A l ih =>
    have := lattice M xs full d r floor A (unionList l)
    rw [show unionList (A::l) = join A (unionList l) by
      funext i; simp [unionList,join]]
    simp only [List.map_cons,List.sum_cons]
    omega

/-- In the dual of the prefix restriction, the nullity of the
common omission is r(P)-r(P ∩ union). -/
theorem omitted (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (d r : Nat) (floor : ∀ A, r*sizeOfMask A xs ≤ d*M.r A)
    (P : Mask α) (l : List (Mask α)) :
    r*sizeOfMask (fun i => P i ∧ ¬unionList l i) xs ≤
    d*(M.r P - M.r (meet P (unionList l))) + (l.map (slack M xs d r)).sum := by
  let U := unionList l
  have split (ys : List α) :
      sizeOfMask (fun i => P i ∧ ¬U i) ys + sizeOfMask (meet P U) ys =
      sizeOfMask P ys := by
    unfold sizeOfMask meet
    induction ys with
    | nil => simp [tally]
    | cons i ys ih =>
      by_cases a : P i <;> by_cases b : U i <;>
        simp [tally,a,b] at ih ⊢ <;> omega
  have c := congrArg (r * ·) (split xs)
  rw [Nat.mul_add] at c
  have b := lattice M xs full d r floor P U
  have u : slack M xs d r U ≤ _ := unionCharge M xs full d r floor l
  have := floor P
  change r*sizeOfMask (fun i => P i ∧ ¬U i) xs ≤ d*(M.r P-M.r (meet P U)) + _
  rw [Nat.mul_sub]
  unfold slack at *
  omega

/-- Two feasible sets, each minimising the tilted slack, where
the meet is allowed for the first pins and the join for the second.
The first is inclusion-minimal. -/
theorem nested (A B : Mask α) (f : Mask α → Nat)
    (sub : f (meet A B)+f (join A B) ≤ f A+f B)
    (small : f (meet A B) ≤ f A → Sub A (meet A B))
    (big : f B ≤ f (join A B)) : Sub A B := by
  intro i h
  exact (small (by omega) i h).2

theorem tilt (a p intersectionCost missing extra t : Rat)
    (ne : 0 ≤ extra) (nt : 0 ≤ t)
    (optimal : a+t*extra ≤ p+t*missing)
    (trim : a+t*extra ≤ intersectionCost)
    (sub : intersectionCost ≤ p+a) :
    a ≤ p+t*missing ∧ t*extra ≤ p := by
  have := Rat.mul_nonneg nt ne
  grind

theorem priceTwo (j v prev cyclic g : Rat) (hj : 2 ≤ j)
    (pos : 0 ≤ v) (hg : 0 ≤ g) (law : j*v-2*cyclic ≤ g)
    (grow : cyclic ≤ (j-1)*(prev-v)) :
    3*v ≤ 2*prev + g := by
  have h : 0 ≤ (j-1)*(2*prev+g-3*v) := by
    have := Rat.mul_nonneg (show 0 ≤ j-2 by grind) hg
    grind
  by_cases e : 3*v ≤ 2*prev + g
  · exact e
  have := Rat.mul_pos (show 0 < j-1 by grind) (show 0 < 3*v-(2*prev+g) by grind)
  grind

end
end LinearMatroid.PrefixPins
