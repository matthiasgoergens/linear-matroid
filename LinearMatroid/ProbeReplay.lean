import LinearMatroid.IntervalClient
import LinearMatroid.ChainProbe

/-! See PROBE_REPLAY.md. A single integer per winner selects its
first safe chain boundary. A sampled extremum then substitutes for
a target throughout a possibly adaptive transcript. -/
namespace LinearMatroid.ProbeReplay
open IntervalClient
variable {α : Type}

/-- Sorted lower boundaries for the neighbours of one winner.
Count only boundaries strictly below the winner. -/
def skip (v : Nat) (xs : List Nat) := (xs.filter (· < v)).length

theorem firstSafe (v : Nat) (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·))
    (a : Nat) (mem : a ∈ xs) (safe : v ≤ a) :
    ∃ b, (xs.drop (skip v xs)).head? = some b ∧ v ≤ b ∧ b ≤ a := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨le,rest⟩ := List.pairwise_cons.mp sorted
    by_cases h : x < v
    · have sub : a ∈ xs := (List.mem_cons.mp mem).resolve_left (by omega)
      simpa [skip,List.filter_cons,h] using ih rest sub
    · have none : xs.filter (· < v) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have := le i hi
        simp; omega
      refine ⟨x,by simp [skip,h,none],by omega,?_⟩
      rcases List.mem_cons.mp mem with rfl|m
      · exact Nat.le_refl _
      exact le _ m

/-- The sum of the skip counts equals the total number of near
incidences. The outer list need not have distinct entries. -/
def incidence (v : α → Nat) (L : α → Nat) (edge : α → α → Bool)
    (x y : α) : Nat := if edge x y && decide (L x < v y) then 1 else 0

theorem transpose (f : α → α → Nat) (xs ys : List α) :
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum =
      (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum := by
  induction xs with
  | nil => induction ys <;> simp_all
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons,List.sum_cons]; omega

theorem budget (v L : α → Nat) (e : α → α → Bool) (xs ys : List α) (d : Nat)
    (few : ∀ x ∈ xs, (ys.map (incidence v L e x)).sum ≤ d) :
    (ys.map (fun y => skip (v y) ((xs.filter (fun x => e x y)).map L))).sum ≤
      xs.length * d := by
  have eq (y : α) : skip (v y) ((xs.filter (fun x => e x y)).map L) =
      (xs.map (fun x => incidence v L e x y)).sum := by
    clear few
    induction xs with
    | nil => simp [skip]
    | cons x xs ih =>
      cases h : e x y <;> by_cases a : L x < v y <;>
        simp [skip,incidence,h,a] at ih ⊢ <;> omega
  simp only [eq]
  rw [transpose (incidence v L e)]
  clear eq
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (ys.map (fun y => incidence v L e x y)).sum ≤ d := few x (by simp)
    specialize ih (fun i hi => few i (by simp [hi]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Each nonexceptional label can use the slot of its sampled
extremum. The witness and extremum may coincide. -/
theorem substitute (c : Client α) (slot lo hi proxy : α → Nat)
    (ok : consistent slot lo hi c)
    (hit : ∀ x, proxy x = slot x ∨
      (∃ y, lo x ≤ slot y ∧ slot y ≤ proxy x ∧ proxy x ≤ slot x) ∨
      (∃ y, slot x ≤ proxy x ∧ proxy x ≤ slot y ∧ slot y ≤ hi x))
    (valid : ∀ x, lo x ≤ slot x ∧ slot x ≤ hi x) :
    run slot c = run proxy c := by
  apply replay slot proxy lo hi c ok
  intro x
  have := valid x
  rcases hit x with h|⟨_,a,b,d⟩|⟨_,a,b,d⟩ <;> omega

end LinearMatroid.ProbeReplay
