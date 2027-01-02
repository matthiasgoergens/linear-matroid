import LinearMatroid.HiddenFrame
import LinearMatroid.TableRoute

/-! Compression of sampled dates and lookup in a tree whose
per-query hits either form one whole prefix class or are empty. -/
namespace LinearMatroid.RankPair
open HiddenFrame TableRounds TableSample TableRoute
variable {α β : Type}

/-- A date outside the span of the sample and the old contraction
cannot reverse a strict comparison between two candidate sets. -/
theorem omitDate {M : Rank α} {F S : Mask α} {x a : α}
    (inside : Sub F S) (possible : Sp M S x) (unused : ¬ Sp M S a) :
    Sp M (add a F) x ↔ Sp M F x := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    have h := exch yes no
    exact unused (substSpan (b := x) (up h (fun y hy => Or.imp id (inside y) hy)) possible)
  · exact fun h => up h (fun _ m => .inr m)

variable {v : α → Nat → β} {bad : α → Nat → Prop}
def hit (bad : α → Nat → Prop) (x : α) (k : Nat) := ∀ i, i ≤ k → ¬bad x i

def coherent (v : α → Nat → β) (bad : α → Nat → Prop) :=
  ∀ x y k, hit bad x k → (hit bad y k ↔ agrees v x y k)

variable {a b y : α} {i j k : Nat}

/-- If a better row exists, the first mismatch of the anchor is
exactly its first split from that row. -/
theorem diverge (coh : coherent v bad) (split : first v y a i)
    (good : hit bad y k) (lost : ¬ hit bad a k) :
    i ≤ k ∧ bad a i ∧ ∀ t, t < i → ¬bad a t := by
  have le : i ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    exact lost ((coh _ _ _ good).mpr (fun t ht => split.2 _ (by omega)))
  have prev (t : Nat) (h : t < i) : ¬bad a t :=
    ((coh y a t (fun z hz => good z (by omega))).mpr
      (fun z hz => split.2 z (by omega))) t (by omega)
  refine ⟨le,?_,prev⟩
  apply Classical.byContradiction
  intro no
  have stay : hit bad a i := by
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with e|lt
    · exact e ▸ no
    · exact prev _ lt
  exact split.1 (((coh y a i (fun z hz => good z (by omega))).mp stay) i (Nat.le_refl _))

/-- A closest sample row b to an improving y must split off at the
same date as the current best sample answer a. -/
theorem departure (coh : coherent v bad) (split : first v y a i)
    (dep : first v y b j) (closest : i ≤ j)
    (good : hit bad y k) (lost : ¬hit bad a k)
    (best : ∀ t, hit bad b t → hit bad a t) : i = j := by
  obtain ⟨le,fail,_⟩ := diverge coh split good lost
  apply Nat.le_antisymm closest
  apply Nat.le_of_not_gt
  intro lt
  have h : hit bad b i :=
    (coh y b i (fun z hz => good z (by omega))).mpr (fun t ht => dep.2 _ (by omega))
  exact best i h i (Nat.le_refl _) fail

/-- A spurious lookup cannot spoil an existing agreement. -/
theorem safe (coh : coherent v bad) (old : hit bad a k)
    (split : first v a b j) (failure : bad a j) : hit bad b k := by
  have lt : k < j := Nat.lt_of_not_ge (fun h => old j h failure)
  exact (coh a b k old).mpr (fun t ht => split.2 t (by omega))

/-- Pairwise comparisons inside a missing class need only one
unweighted predicate at the known first difference. -/
theorem tournament (coh : coherent v bad) (split : first v a b j)
    (old : hit bad a k) (accept : ¬bad b j) : hit bad b k := by
  apply Classical.byContradiction
  intro no
  exact accept (diverge coh split old no).2.1
end LinearMatroid.RankPair
