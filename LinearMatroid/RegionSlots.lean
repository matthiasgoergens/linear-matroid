import Std

/-! A sink-first decomposition bounds the number of non-reversible home edges. -/
namespace LinearMatroid.RegionSlots

/-- For each cut the first number is the mass before it and the
second the remaining mass. -/
def gaps (w : Nat) (xs : List Nat) : Prop :=
  ∀ l r, xs = l ++ r → l.sum ≤ w ∨ r.sum ≤ w

theorem separator (w : Nat) (xs : List Nat) (h : gaps w xs) (big : w < xs.sum) :
    ∃ l x r, xs = l ++ x :: r ∧ l.sum ≤ w ∧ r.sum ≤ w := by
  suffices ∀ l r : List Nat, xs = l ++ r → l.sum ≤ w →
      ∃ a y b, xs = a ++ y :: b ∧ a.sum ≤ w ∧ b.sum ≤ w from
    this [] xs (by simp) (by simp)
  intro l r
  induction r generalizing l with
  | nil =>
    simp only [List.append_nil]
    intro e
    rw [← e]
    omega
  | cons x r ih =>
    intro e hl
    have g : xs = (l ++ [x]) ++ r := by simp [e]
    rcases h _ _ g with a | b
    · exact ih _ g a
    · exact ⟨l,x,r,e,hl,b⟩

/-- A closed set of s internal requests reaches at most s occupied
internal homes and d-c other slots. -/
theorem gap (s c d q : Nat) (size : s ≤ c) (fit : c ≤ d)
    (expansion : min s (d-s) ≤ q * ((s + (d-c)) - s)) :
    s ≤ q*(d-c) ∨ c-s ≤ q*(d-c) := by
  rw [Nat.add_sub_cancel_left] at expansion
  omega

/-- A matching of edges from later to earlier components can be
charged once to each endpoint outside the separator component. -/
def bill (ps : List (Nat × Nat)) (i : Nat) :=
  (ps.filter (fun p => p.2 < i)).length + (ps.filter (fun p => i < p.1)).length

theorem descending (ps : List (Nat × Nat)) (i : Nat)
    (h : ∀ p ∈ ps, p.2 < p.1) : ps.length ≤ bill ps i := by
  unfold bill
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := h p (by simp)
    have b := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.filter_cons, decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem charge (ps : List (Nat × Nat)) (xs : List Nat) (w : Nat)
    (h : gaps w xs) (down : ∀ p ∈ ps, p.2 < p.1)
    (size : ps.length ≤ xs.sum)
    (matching : ∀ l x r, xs = l ++ x :: r → bill ps l.length ≤ l.sum + r.sum) :
    ps.length ≤ 2*w := by
  by_cases big : w < xs.sum
  · obtain ⟨l,x,r,e,a,b⟩ := separator w xs h big
    have := matching l x r e
    have := descending ps l.length down
    omega
  omega

end LinearMatroid.RegionSlots
