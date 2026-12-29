import LinearMatroid.ProductRows
import LinearMatroid.LocalRecord

namespace LinearMatroid.GroupRows
open LastBit ProductRows

/-- Chord through l and 1/2, with a charge for lower outliers. -/
theorem chord (x l : Rat) (lo : 0 ≤ x) (hi : x ≤ 1/2) :
    (1/2-l)*x + l/2 ≤ x*(1-x) + (if l ≤ x then 0 else l-x) / 2 := by
  by_cases h : l ≤ x
  · rw [ite_eq_left h]
    have := Rat.mul_nonneg (show 0 ≤ x-l by grind) (show 0 ≤ 1/2-x by grind)
    grind
  · rw [ite_eq_right h]
    have := Rat.mul_nonneg lo (show 0 ≤ l-x by grind)
    grind

/-- Total conditional variance after any experiment, using its Bayes
error and the shortfall of the cheapest partial guesses. -/
theorem pairPrice (x l d n v deficit cost : Rat)
    (floor : d*n ≤ x + cost) (short : 2*deficit ≤ cost)
    (range : 0 ≤ l ∧ l ≤ 1/2) (nn : 0 ≤ cost)
    (sum : (1/2-l)*x+l*n/2 ≤ v + deficit/2) :
    ((1/2-l)*d + l/2)*n ≤ v + cost := by
  have := Rat.mul_nonneg (show 0 ≤ 1/2-l by grind) (show 0 ≤ x+cost-d*n by grind)
  have := Rat.mul_nonneg range.1 nn
  grind

variable {α β : Type} {ok : α → β → Bool}

/-- All masks cover at most k rows after removing exceptional indices. -/
def Thin (ok : α → β → Bool) (xs : List α) (k : Nat) :=
  ∀ b, (xs.filter (fun x => ok x b)).length ≤ k

theorem menu {xs : List α} {k : Nat} (h : Thin ok xs k) (bs : List β) :
    (xs.filter (fun x => bs.any (ok x))).length ≤ bs.length*k := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have u (ys : List α) :
        (ys.filter (fun x => (b::bs).any (ok x))).length ≤
        (ys.filter (fun x => ok x b)).length +
        (ys.filter (fun x => bs.any (ok x))).length := by
      induction ys with
      | nil => simp
      | cons y ys hy =>
        cases e : ok y b <;> cases g : bs.any (ok y) <;>
          simp [e,g] at * <;> omega
    have := h b
    have := u xs
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem filtered {xs : List α} {k : Nat} (h : Thin ok xs k) (q : α → Bool) :
    Thin ok (xs.filter q) k := by
  intro b
  apply Nat.le_trans _ (h b)
  exact ((List.filter_sublist (p := q) (l := xs)).filter _).length_le

theorem suffix (t : Tree α (List β)) (xs : List α) {k m : Nat}
    (h : Thin ok xs k) (bound : ∀ x ∈ xs, (run t x).length ≤ m) :
    hits ok t xs ≤ leaves t * (m*k) := by
  induction t generalizing xs with
  | stop bs =>
    cases xs with
    | nil => simp [hits]
    | cons x xs =>
      have hb : bs.length ≤ m := bound x (by simp)
      simpa [hits, run, leaves] using
        Nat.le_trans (menu h bs) (Nat.mul_le_mul_right k hb)
  | ask q l r il ir =>
    specialize il _ (filtered h q) (by
      intro x hx
      obtain ⟨mem,e⟩ := List.mem_filter.mp hx
      simpa [run,e] using bound x mem)
    specialize ir _ (filtered h (fun x => !q x)) (by
      intro x hx
      obtain ⟨mem,e⟩ := List.mem_filter.mp hx
      simp at e
      simpa [run,e] using bound x mem)
    rw [ProductRows.splitHits, leaves, Nat.add_mul]
    exact Nat.add_le_add il ir

end LinearMatroid.GroupRows
