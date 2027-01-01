import Std

/-! Counting for the field batch bound. The three sets of symbols are
charged only at first differences. -/
namespace LinearMatroid.FieldBatch

def touch (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem incidence (xs : List α) (a b c : α → Bool) :
    (xs.filter (fun x => touch (a x) (b x) (c x))).length ≤
      (xs.filter (fun x => a x && b x)).length +
      (xs.filter (fun x => a x && c x)).length +
      (xs.filter (fun x => b x && c x)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : a x <;> cases k : b x <;> cases l : c x <;>
      simp only [List.filter_cons,touch,h,k,l] at * <;> simp_all <;> omega

theorem pairs (a b c t : Nat) (total : a+b+c ≤ 2*t) :
    3*(a*b+a*c+b*c) ≤ 4*t*t := by
  have sq (u v : Nat) : 2*u*v ≤ u*u+v*v := by
    rcases Nat.le_total u v with h|h <;>
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h <;>
      have := Nat.zero_le (d*d) <;> grind
  have := sq a b
  have := sq b c
  have := sq a c
  have := Nat.mul_le_mul total total
  grind

/-- For t comparisons and cap s, linearise the quadratic bound using
an arbitrary integer scale h. This avoids any second moment of t. -/
theorem leaf (s h t q a b c hits : Nat)
    (total : a+b+c ≤ 2*t) (cap : hits ≤ s)
    (inc : hits ≤ (a*b+a*c+b*c)*q) :
    3*h*hits ≤ (3*s+4*h*h*q)*t := by
  by_cases le : h ≤ t
  · have := Nat.mul_le_mul le cap
    have := Nat.zero_le (4*h*h*q*t)
    grind
  · have u := Nat.mul_le_mul_left (3*h) inc
    have v := Nat.mul_le_mul_right (h*q) (pairs a b c t total)
    have w := Nat.mul_le_mul_right (4*h*q*t) (show t ≤ h by omega)
    have := Nat.zero_le (3*s*t)
    grind

/-- Two sufficiently small digit ranks force a winner irrespective
of the remaining symbol, for q = 2k. -/
theorem product (k a b c : Nat) (ha : 4*a < k) (hb : 4*b < k)
    (hc : c < 2*k) : a+b+c ≤ 3*k-2 := by omega

/-- An incorrect offset pairs distinct independent orientation bits.
Either straight or crossed orientations can be required per pair. -/
def orientations : List Bool → List Bool → Prop
  | [], [] => True
  | s::ss, a::b::t => (a != b) = s ∧ orientations ss t
  | _, _ => False

def tapes : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (tapes n).map (false :: ·) ++ (tapes n).map (true :: ·)

open Classical in
theorem forced (ss : List Bool) :
    ((tapes (2*ss.length)).filter (fun t => decide (orientations ss t))).length *
      2^ss.length = (tapes (2*ss.length)).length := by
  induction ss with
  | nil => simp [tapes,List.filter_cons,orientations]; split <;> grind
  | cons s ss ih =>
    have empty (ts : List (List Bool)) : ts.filter (fun _ => false) = [] := by
      induction ts <;> simp_all
    cases s <;>
      simp [Nat.mul_add, tapes, List.filter_append,List.filter_map,
        Function.comp_def, orientations, Nat.pow_succ,empty] <;> grind

end LinearMatroid.FieldBatch
