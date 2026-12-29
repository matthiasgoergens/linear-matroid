import LinearMatroid.FractionalClaims
import LinearMatroid.PriceChain

/-! A deterministic hitting set after price probes. -/
namespace LinearMatroid.UniformFilter
open Classical ChainClaims
variable {α : Type}

theorem core (x w u : Nat) (neq : x ≠ w) (known : x ≤ u) :
    u ≤ w → x < w := by omega

/-- The last chain member through w is j. The upper certificate u
is at least as good as a successful comparison with j. -/
theorem captured (x w u j : Nat) (hit : x < w)
    (probe : x < j → u ≤ j) (bound : j ≤ w)
    (separated : u = x ∨ ∃ c, x < c ∧ c ≤ j) : u ≤ w := by
  rcases separated with eq | ⟨c,h,g⟩
  · omega
  · exact Nat.le_trans (probe (by omega)) bound

/-- The public order and one integer per group recover its core. -/
theorem decode (u : α → Nat) (xs : List α) (w : Nat)
    (sorted : xs.Pairwise (fun x y => u x ≤ u y)) :
    xs.take (xs.filter (fun x => decide (u x ≤ w))).length =
      xs.filter (fun x => decide (u x ≤ w)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le, rest⟩ := List.pairwise_cons.mp sorted
    by_cases h : u x ≤ w
    · simp [h, ih rest]
    · have none : xs.filter (fun y => decide (u y ≤ w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have := le y hy
        simp; omega
      simp [h, none]

/-- Greedily hit all large masks. There are no probabilistic axioms
or assumptions on the overlap of the masks. -/
theorem hit (E : List α) (pos : 0 < E.length) (family : List (α → Prop))
    (large : ∀ p ∈ family, E.length ≤ 8 * count E p)
    (k : Nat) (few : 7^k * family.length < 8^k) :
    ∃ S : List α, S ⊆ E ∧ S.length ≤ k ∧ ∀ p ∈ family, ∃ x ∈ S, p x := by
  induction k generalizing family with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at few
    have : family = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [this]⟩
  | succ k ih =>
    have lo : family.length * E.length ≤ 8 * (family.map fun p => count E p).sum := by
      clear few
      induction family with
      | nil => simp
      | cons p l h =>
        have := h (fun q m => large q (.tail _ m))
        have := large p (.head _)
        simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.mul_add]
        omega
    obtain ⟨x,hx,good⟩ := FractionalClaims.average family E (fun p y => p y) 8 pos lo
    let left := family.filter (fun p => decide (¬ p x))
    have exactCount : left.length + count family (fun p => p x) = family.length := by
      unfold left count
      clear few large lo good
      induction family with
      | nil => rfl
      | cons p l h => by_cases b : p x <;> simp [b] at h ⊢ <;> omega
    have next : 7^k * left.length < 8^k := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc] at few
      have l := Nat.mul_le_mul_left (7^k)
        (show 8 * left.length ≤ 7 * family.length by omega)
      rw [Nat.mul_left_comm] at l
      omega
    obtain ⟨S,sub,size,h⟩ := ih left (fun p hp => large p (List.mem_filter.mp hp).1) next
    refine ⟨x::S, List.cons_subset.mpr ⟨hx,sub⟩, by simp; omega, ?_⟩
    intro p hp
    by_cases b : p x
    · exact ⟨x, .head _, b⟩
    obtain ⟨y,hy,ok⟩ := h p (by simp [left,hp,b])
    exact ⟨y, .tail _ hy,ok⟩

theorem low (n r a z : Nat) (rank : 65536*r ≤ n)
    (sample : 8*a ≤ n + 8*r) (miss : 32*z ≤ 5*n) :
    3*(a+r+z) ≤ n := by omega

/-- Weights scaled by eight. -/
theorem general (n r cover s : Nat) (dual : 2*r ≤ n)
    (small : 262144*cover ≤ n) (sub : s ≤ n) :
    (n ≤ 4*s → 65536*cover ≤ s ∧
      16*(3*s+8*(r+cover)) ≤ 15*(8*n)) ∧
    (4*s < n → 16*(8*(r+cover+s)) ≤ 15*(8*n)) := by omega

end LinearMatroid.UniformFilter
