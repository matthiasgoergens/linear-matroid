import LinearMatroid.FirstBatch

/-! Count rank windows and their false reports under restriction. -/
namespace LinearMatroid.WinnerWindow
open Classical
noncomputable section

/-- The sought ranks are a half-open interval [i,j). The two child
intervals are relative to the starts of their respective lists. -/
theorem split (l r i j : Nat) (ij : i ≤ j) (endBound : j ≤ l+r) :
    min i l ≤ min j l ∧ min j l ≤ l ∧ i-l ≤ j-l ∧ j-l ≤ r ∧
    (min j l - min i l) + ((j-l) - (i-l)) = j-i := by omega

/-- Per depth at most two boundary cells require further splitting.
Here m is their parent size and k the terminal size threshold. -/
theorem path (m k x cost : Nat) (hk : 0 < k) (big : k < m)
    (child : 2*x ≤ m+1) (recCost : cost ≤ 3*x) :
    m + cost ≤ 3*m := by omega

/-- Starting at u, exactly s distinct ranks are included, in one
interval or two. -/
theorem wrap (r s u : Nat) (hs : s ≤ r) (hu : u < r) :
    u ≤ min (u+s) r ∧ u+s-r ≤ u ∧
    (min (u+s) r - u) + (u+s-r) = s := by omega

def hit (r s u i : Nat) : Prop :=
  (u ≤ i ∧ i < min (u+s) r) ∨ i < u+s-r

/-- For fixed rank i, the same circle read backwards counts starts. -/
theorem reverse (r s u i : Nat) (hs : s ≤ r) (hu : u < r) (hi : i < r) :
    hit r s u i ↔ hit r s (r-1-i) (r-1-u) := by
  unfold hit
  omega

theorem countBelow (n a : Nat) :
    ((List.range n).filter (fun u => decide (u < a))).length = min n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < a <;> simp [h] <;> omega

theorem marginal (r s i : Nat) (hs : s ≤ r) (hi : i < r) :
    ((List.range r).filter (fun u => decide (hit r s u i))).length = s := by
  have id (us : List Nat) (h : ∀ u ∈ us, u < r) :
      (us.filter (fun u => decide (hit r s u i))).length +
      (us.filter (fun u => decide (u < i+1-s))).length +
      (us.filter (fun u => decide (u < r+i+1-s))).length =
      us.length + (us.filter (fun u => decide (u < i+1))).length := by
    induction us with
    | nil => simp
    | cons u us ih =>
      have hu := h u (by simp)
      specialize ih (fun v hv => h v (by simp [hv]))
      simp only [List.filter_cons, decide_eq_true_eq, List.length_cons]
      unfold hit at *
      split <;> split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
  have eq := id (List.range r) (by simp)
  simp only [countBelow, List.length_range] at eq
  omega

variable {α : Type}
theorem errors (M : Rank α) (A : Mask α) (xs : List α) :
    tally (fun x t => takeItem M A x t ∧ ¬takeItem M (fun _ => True) x t) xs +
    tally (fun x t => A x ∧ takeItem M (fun _ => True) x t) xs = M.r (seen A xs) := by
  rw [← greedy_rank]
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have := fun (h : A x) (w : takeItem M (fun _ => True) x t) =>
      restrict_take (fun _ _ => trivial) h w
    have : takeItem M A x t → A x := fun w => w.1
    simp only [tally]
    split <;> split <;> split <;> grind

end
end LinearMatroid.WinnerWindow
