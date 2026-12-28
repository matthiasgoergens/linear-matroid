import LinearMatroid.ForestLists
import LinearMatroid.LoadReplay

/-! Charging hidden split messages to the continuations removed by
a public choice. All prices are binary integer exponents. -/
namespace LinearMatroid.FutureTrees

/-- Counts of continuations on the children of a single split. -/
def future (xs : List Nat) := (xs.map Nat.log2).sum

theorem capacity (xs : List Nat) (pos : ∀ x ∈ xs, x ≠ 0) :
    2 ^ future xs ≤ xs.prod := by
  induction xs with
  | nil => simp [future]
  | cons x xs ih =>
    have h := Nat.log2_self_le (pos x (by simp))
    have g := ih (fun a ha => pos a (by simp [ha]))
    simpa only [future,List.map_cons,List.sum_cons,List.prod_cons,Nat.pow_add]
      using Nat.mul_le_mul h g

def count (menu : List (List Nat)) := (menu.map List.prod).sum

theorem units (menu : List (List Nat))
    (pos : ∀ xs ∈ menu, ∀ x ∈ xs, x ≠ 0) :
    (menu.map (fun xs => 2 ^ future xs)).sum ≤ count menu := by
  induction menu with
  | nil => simp [count]
  | cons xs menu ih =>
    have h := capacity xs (pos xs (by simp))
    have g := ih (fun ys hy => pos ys (by simp [hy]))
    simpa only [count,List.map_cons,List.sum_cons] using Nat.add_le_add h g

/-- Use 2^future units out of 2^(1+floor log count) for each option. -/
theorem kraft (menu : List (List Nat))
    (pos : ∀ xs ∈ menu, ∀ x ∈ xs, x ≠ 0) :
    (menu.map (fun xs => 2 ^ future xs)).sum < 2 ^ ((count menu).log2 + 1) :=
  Nat.lt_of_le_of_lt (units menu pos) Nat.lt_log2_self

private theorem memberLe {x : Nat} {l : List Nat} (mem : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at mem
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with h | h
    · omega
    · have := ih h
      omega

theorem dropNonneg (menu : List (List Nat))
    (pos : ∀ xs ∈ menu, ∀ x ∈ xs, x ≠ 0)
    (xs : List Nat) (mem : xs ∈ menu) : future xs ≤ (count menu).log2 := by
  have lt := kraft menu pos
  have h : 2 ^ future xs ≤ (menu.map (fun ys => 2 ^ future ys)).sum :=
    memberLe (List.mem_map.mpr ⟨xs,mem,rfl⟩)
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (count menu).log2 + 1 ≤ future xs by omega)
  omega

/-- Pending potential, hidden drops, public cover plus skips,
unresolved forecasts and hidden skips. A step replaces the public
call by its own children. The hidden children never run. -/
inductive Run (a : Nat) : Nat → Nat → Nat → Nat → Nat → Prop
  | done (p : Nat) : Run a p 0 0 0 0
  | step {p rest h u x f r t e i s : Nat}
      (valid : h ≤ p)
      (choice : u + a*e ≤ h + a*(i+s))
      (next : Run a (rest+u) x f r t) :
      Run a (rest+p) (p-h+x) (e+f) (i+r) (s+t)

theorem telescope {a p x f r t : Nat} (run : Run a p x f r t) :
    x + a*f ≤ p + a*(r+t) := by
  induction run with
  | done => simp
  | step valid choice _ ih =>
    simp only [Nat.mul_add] at choice ih ⊢
    omega

/-- The population bill includes the extra Kraft bit per visit.
The public error and hidden description are bounded together. -/
theorem accuracy (n c p x f r t j : Nat) (hc : 1 ≤ c)
    (run : Run (65536*c) p x f r t)
    (root : p ≤ 16*c*n) (small : 65536*t ≤ n)
    (patch : j ≤ 2*f)
    (reward : 131072*c*r ≤ 32*n + x + c*j) :
    96*f ≤ n := by
  have h := telescope run
  have h1 := Nat.mul_le_mul_left c patch
  have h2 := Nat.mul_le_mul_left c small
  have h3 := Nat.mul_le_mul_right n hc
  apply Nat.le_of_mul_le_mul_left _ hc
  grind

end LinearMatroid.FutureTrees
