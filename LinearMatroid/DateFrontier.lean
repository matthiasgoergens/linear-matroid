import LinearMatroid.NestedReports

namespace LinearMatroid.DateFrontier

/-- An insertion position in a sorted list of distinct live dates.
Odd positions join groups, even positions open gaps. -/
def code (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x < y then 0 else if x = y then 1 else 2 + code x ys

theorem bound (x : Nat) (xs : List Nat) : code x xs ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [code]
  | cons y ys ih =>
    simp only [code,List.length_cons]
    split <;> first | omega | (split <;> omega)

/-- Recover all comparisons to old groups even if the decoder does
not know their dates. -/
theorem decode (x : Nat) (xs : List Nat) (sorted : xs.Pairwise (· < ·))
    (i : Nat) (hi : i < xs.length) :
    (code x xs < 2*i+1 ↔ x < xs[i]) ∧
    (code x xs = 2*i+1 ↔ x = xs[i]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero,code]
      split <;> first | omega | (split <;> omega)
    | succ j =>
      have hj : j < ys.length := by simpa using hi
      have hy := head _ (List.getElem_mem hj)
      have t := ih tail j hj
      simp only [List.getElem_cons_succ,code]
      split <;> first | omega | (split <;> omega)

variable {α : Type}

/-- Each waiting label lies above some minimal label in the remaining
finite partial order. Only that consequence of finiteness is used. -/
theorem nextDate (date : α → Nat) (live waiting : α → Prop)
    (above : ∀ y, waiting y → ∃ z, live z ∧ date z ≤ date y)
    (x : α) (least : ∀ z, live z → date x ≤ date z) :
    ∀ y, waiting y → date x ≤ date y := by
  intro y hy
  obtain ⟨z,hz,le⟩ := above y hy
  exact Nat.le_trans (least z hz) le

/-- With no order arc between distinct frontier vertices all their
date intervals meet at the greatest lower endpoint. -/
theorem common (lo hi : α → Nat) (rel : α → α → Prop) (live : α → Prop)
    (disjoint : ∀ x y, hi x < lo y → rel x y)
    (anti : ∀ x y, live x → live y → ¬rel x y)
    (z : α) (hz : live z) (greatest : ∀ y, live y → lo y ≤ lo z) :
    ∀ x, live x → lo x ≤ lo z ∧ lo z ≤ hi x := by
  intro x hx
  exact ⟨greatest x hx,Nat.le_of_not_lt fun bad => anti x z hx hz (disjoint x z bad)⟩

/-- Incomparability forbids even a single forward exchange between
the two retained paths. -/
theorem separate (rel arc : α → α → Prop)
    (inside : α → α → Prop)
    (lift : ∀ x y a b, inside x a → inside y b → arc a b → rel x y)
    (x y : α) (inc : ¬rel x y) :
    ∀ a b, inside x a → inside y b → ¬arc a b :=
  fun a b ha hb edge => inc (lift x y a b ha hb edge)

/-- P unpacked targets. A path has at most 65536 edges. Its two
endpoint costs plus the insertion word fit the likelihood budget. -/
theorem bill (n P E D J R T : Nat)
    (force : 2^20*P ≤ 8*n + J + 65542*P + 2*E)
    (paths : E ≤ 2^16*P)
    (weighted : 2^32*R ≤ 8*n + J + 2*D)
    (patch : J ≤ 2*(R+T)) (tiny : 2^24*T ≤ n)
    (fail : n < 2^16*(R+T)) :
    2^14*n < D ∧ 2^24*P < D :=
  NestedReports.bill n P E D J R T force paths weighted patch tiny fail

end LinearMatroid.DateFrontier
