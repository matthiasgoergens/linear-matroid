import Std

/-! Isolation for merging noisy greedy projections. Rows are current blocks.
A live parent has only exact rows. Bad rows may have arbitrary parents. -/
namespace LinearMatroid.CollisionPartition

variable {R K P : Type}

inductive Path (out : R → List K) (x : R) : R → Prop where
  | here : Path out x x
  | step {y z : R} (prev : Path out x y) (k : K)
      (left : k ∈ out y) (right : k ∈ out z) : Path out x z

/-- Exact case. Every partition into parents with disjoint envelopes
containing the subanswers is respected by connected-component merging. -/
theorem refines (out : R → List K) (parent : R → P) (env : P → K → Prop)
    (sub : ∀ i k, k ∈ out i → env (parent i) k)
    (unique : ∀ p q k, env p k → env q k → p = q)
    {x y : R} (path : Path out x y) : parent x = parent y := by
  induction path with
  | here => rfl
  | step prev k l r ih => exact ih.trans (unique _ _ k (sub _ k l) (sub _ k r))

/-- Charge at most one live parent per key in a bad prediction.
Unused keys can be assigned any owner. -/
def charges (out : R → List K) (owner : K → P) (bad : List R) :=
  (bad.flatMap out).map owner

theorem budget (out : R → List K) (owner : K → P) (bad : List R)
    (d : Nat) (cap : ∀ i, (out i).length ≤ d) :
    (charges out owner bad).length ≤ bad.length * d := by
  unfold charges
  rw [List.length_map]
  induction bad with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := cap i
    omega

/-- A path starting in an uncharged good parent never reaches a bad row.
This even excludes secondary propagation through another good parent. -/
theorem isolated (out : R → List K) (parent : R → P) (owner : K → P)
    (bad : List R)
    (owns : ∀ i, i ∉ bad → ∀ k ∈ out i, owner k = parent i)
    {x y : R} (start : x ∉ bad) (free : parent x ∉ charges out owner bad)
    (path : Path out x y) : y ∉ bad ∧ parent x = parent y := by
  induction path with
  | here => exact ⟨start,rfl⟩
  | @step u v prev k l r ih =>
    have eq := (owns u ih.1 k l).trans ih.2.symm
    have safe : v ∉ bad := by
      intro h
      exact free (List.mem_map.mpr ⟨k, List.mem_flatMap.mpr ⟨v,h,r⟩,eq⟩)
    exact ⟨safe,eq.symm.trans (owns v safe k r)⟩

/-- A parent which is still unstable after t rounds must have started
with at least t+2 pieces. -/
theorem rounds (count : Nat → Nat) (stable : Nat → Prop)
    (fixed : ∀ i, stable i → stable (i+1))
    (drop : ∀ i, ¬ stable i → count (i+1) < count i)
    (small : ∀ i, count i ≤ 1 → stable i)
    (t : Nat) (size : count 0 ≤ t+1) : stable t := by
  apply Classical.byContradiction
  intro h
  have aux : ∀ i, ¬ stable i → count i + i ≤ count 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro no
      have prev := mt (fixed i) no
      have := drop i prev
      specialize ih prev
      omega
  have := aux t h
  exact h (small t (by omega))

end LinearMatroid.CollisionPartition
