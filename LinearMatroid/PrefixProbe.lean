import LinearMatroid.ChainProbe

/-! An arbitrary list is probed by testing whether its prefix is safe.
Buckets retain maxima. An isolated first violation is always retained. -/
namespace LinearMatroid.PrefixProbe

/-- The greatest key in a bucket containing an isolated violation
is that violation. Positions are used as label identities. -/
theorem isolated (key color : Nat → Nat) (limit first winner : Nat)
    (bad : limit < key first)
    (same : color winner = color first)
    (best : key first ≤ key winner)
    (alone : ∀ i, limit < key i → color i = color first → i = first) :
    winner = first :=
  alone winner (Nat.lt_of_lt_of_le bad best) same

/-- Using retained positions only gives the same safety test at
every prefix, provided we caught the first violation if one exists. -/
theorem faithful (bad kept : Nat → Prop) (cap : Nat)
    (catchFirst : ∀ i, i ≤ cap → bad i → (∀ j, j < i → ¬ bad j) → kept i)
    (q : Nat) (le : q ≤ cap) :
    (∀ i, i ≤ q → kept i → ¬ bad i) ↔ (∀ i, i ≤ q → ¬ bad i) := by
  refine ⟨?_, fun h i hi _ => h i hi⟩
  intro h i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi bi
    exact h i hi (catchFirst i (by omega) bi (fun j hj => ih j hj (by omega))) bi

/-- A safe forecast lost by cutting to the last certified prefix
could have flipped at the leaf of the row tree. -/
theorem lost (j slot nextCap : Nat)
    (safe : j ≤ slot) (lostNow : nextCap < j) :
    ChainProbe.flip slot nextCap j := by
  unfold ChainProbe.flip
  omega

/-- The charged row has no more violations than occur before
the first old-sample hit, regardless of how its cap was chosen. -/
theorem beforeHit (old : Nat → Bool) (indices : List Nat) (cap : Nat)
    (sorted : indices.Pairwise (· < ·))
    (safe : ∀ i, i ≤ cap → i ∈ indices → old i = false) :
    (indices.filter (fun i => decide (i ≤ cap))).length ≤
      (indices.takeWhile (fun i => !(old i))).length := by
  induction indices with
  | nil => simp
  | cons i t ih =>
    rw [List.pairwise_cons] at sorted
    specialize ih sorted.2 (fun j u v => safe j u (by simp [v]))
    by_cases h : i ≤ cap
    · simp [h,safe i h (by simp),ih]
    · have e : t.filter (fun j => decide (j ≤ cap)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have := sorted.1 j hj
        simp; omega
      simp [h,e]

/-- Add 2^a copies per survivor at depth a+c. The extra
weight is at most one part in 2^c of the original mass. -/
theorem step (w k a c : Nat) (small : 2^(a+c)*k ≤ w) :
    2^c*(w + 2^a*k) ≤ (2^c+1)*w := by
  rw [Nat.add_comm a c,Nat.pow_add,Nat.mul_assoc] at small
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  omega

end LinearMatroid.PrefixProbe

namespace LinearMatroid.PrefixProbe

/-- d blockers are permitted. Keep the first d+1 bad positions in
the capped list. This suffices for all queries, even adaptive ones. -/
theorem tolerant (d : Nat) (bad : List Nat)
    (sorted : bad.Pairwise (· < ·)) (keep : Nat → Bool)
    (hit : ∀ i ∈ bad.take (d+1), keep i = true) (q : Nat) :
    ((bad.filter keep).filter (fun i => decide (i ≤ q))).length ≤ d ↔
      (bad.filter (fun i => decide (i ≤ q))).length ≤ d := by
  induction bad generalizing d with
  | nil => simp
  | cons x xs ih =>
    have yes := hit x (by simp)
    rw [List.pairwise_cons] at sorted
    by_cases h : x ≤ q
    · cases d with
      | zero => simp [yes,h]
      | succ d =>
        have r := ih d sorted.2 (fun i hi => hit i (by simp [hi]))
        simpa [yes,h] using r
    · have none (l : List Nat) (sub : l ⊆ xs) :
          l.filter (fun i => decide (i ≤ q)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i hi
        have := sorted.1 i (sub hi)
        simp; omega
      simp only [List.filter_cons,yes,h,decide_false,ite_false,ite_true,
        Bool.false_eq_true,none xs (List.Subset.refl _),
        none (xs.filter keep) List.filter_sublist.subset]

end LinearMatroid.PrefixProbe
