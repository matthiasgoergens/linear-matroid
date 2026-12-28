import Std

/-! An ordered list of anchors can keep retired entries even though only
live entries are used to choose a slot. We bound the extra work needed
to place a new anchor among the retired entries of its live slot. -/
namespace LinearMatroid.RetiredAnchor

/-- The insertion is skipped on a central interval of slots. Below its
cutoff the omitted interval has at least the threshold error density.
Consequently each remaining tail has low density. Retirement requires
twice the threshold density on disjoint first-retirement histories.
All masses are counts in common units. -/
theorem tail (q total bad skipMass obad retire : Nat)
    (below : q * bad ≤ total) (stop : skipMass ≤ q * obad)
    (stale : 2 * retire ≤ q * (bad - obad)) :
    2 * retire ≤ total - skipMass := by rw [Nat.mul_sub] at stale; omega

/-- Suffix sums control the entire expected distance charge. -/
def bill (s : List (Nat × Nat)) : Nat :=
  match s with
  | [] => 0
  | a::t => a.1 + (t.map Prod.fst).sum + bill t

def lost (s : List (Nat × Nat)) : Nat :=
  match s with
  | [] => 0
  | a::t => a.2 + (t.map Prod.snd).sum + lost t

theorem average (s : List (Nat × Nat))
    (h : ∀ i, 2 * ((s.drop i).map Prod.snd).sum ≤ ((s.drop i).map Prod.fst).sum) :
    2 * lost s ≤ bill s := by
  induction s with
  | nil => simp [lost,bill]
  | cons a t ih =>
    have z := ih (fun i => by simpa using h (i+1))
    have e := h 0
    simp only [List.drop_zero,List.map_cons,List.sum_cons] at e
    rw [lost,bill]
    omega

def credit (g : Nat) := (g+1).log2

theorem mono {a b : Nat} (h : a ≤ b) : credit a ≤ credit b := by
  unfold credit
  apply (Nat.le_log2 (by omega : b+1 ≠ 0)).mpr
  exact Nat.le_trans (Nat.log2_self_le (by omega : a+1 ≠ 0)) (by omega)

/-- Charge a successful permanent split to the increase of the total
logarithmic potential over all gaps, with one unit of overhead. -/
theorem split (l r d : Nat) (a : d ≤ l) (b : d ≤ r) :
    credit d + credit (l+r) ≤ credit l + credit r + 1 := by
  have e := mono (show l+r ≤ 2 * max l r + 1 by omega)
  have u (m : Nat) : credit (2*m+1) ≤ credit m + 1 := by
    unfold credit
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (by omega : 2*m+1+1 ≠ 0)).mpr
    rw [Nat.pow_succ]
    have h := Nat.lt_log2_self (n := m+1)
    omega
  have v := u (max l r)
  have := mono a
  have := mono b
  rcases Nat.le_total l r with h|h
  · rw [Nat.max_eq_right h] at e v
    omega
  · rw [Nat.max_eq_left h] at e v
    omega

inductive Trace where
  | gap (count : Nat)
  | cut (dist : Nat) (left right : Trace)

def count : Trace → Nat
  | .gap g => g
  | .cut _ l r => count l + count r

def work : Trace → Nat
  | .gap _ => 0
  | .cut d l r => credit d + work l + work r

def cuts : Trace → Nat
  | .gap _ => 0
  | .cut _ l r => cuts l + cuts r + 1

def legal : Trace → Prop
  | .gap _ => True
  | .cut d l r => d ≤ count l ∧ d ≤ count r ∧ legal l ∧ legal r

theorem telescoping (t : Trace) (ok : legal t) :
    work t + credit (count t) ≤ count t + cuts t + cuts t + 1 := by
  induction t with
  | gap g =>
    have := Nat.log2_le_self (g+1)
    simp only [work,credit,count,cuts]
    omega
  | cut d l r il ir =>
    obtain ⟨a,b,x,y⟩ := ok
    have := split _ _ _ a b
    have := il x
    have := ir y
    simp only [work,count,cuts]
    omega

end LinearMatroid.RetiredAnchor
