import LinearMatroid.RowSplit
import LinearMatroid.TableRoute

/-! A pair of rows as an external query against singleton rows.
All ranks in the symbol construction are dual ranks. -/
namespace LinearMatroid.TripleTable
open PairTower TableRounds TableRoute
variable {α β : Type} {M : Rank α} {K U : Mask α} {i j k l w : α}

/-- An element outside the flat stays outside after adjoining two
elements of its closure. -/
theorem outside (sub : Sub K U) (a : up M U i)
    (b : ¬ up M U k) (c : ¬ up M U l) :
    up M (add l (add k K)) i := by
  have one {S : Mask α} {x : α} (yes : up M S i) (no : ¬ up M S x) :
      up M (add x S) i := by
    have := M.step x (add i S)
    unfold up at *
    rw [commute i x]
    omega
  have d := one (S := add k U) (one a b)
    (show ¬ up M (add k U) l from fun p => c (Rank.smaller (fun _ h => .inr h) p))
  exact Rank.smaller (fun y h => Or.imp id (Or.imp id (sub y)) h) d

/-- The two possible pivots w and i induce exactly the same
parallelism test on the stored rows. -/
theorem unchanged (sub : Sub K U) (a : up M U i)
    (b : ¬ up M U k) (c : ¬ up M U l) :
    up M (add k (add i K)) l ↔ up M (add k K) l := by
  have d := outside sub a b c
  have e : up M (add k K) i := Rank.smaller (fun _ h => .inr h) d
  have := M.step i (add k K)
  have := M.step i (add l (add k K))
  unfold up at *
  rw [commute k i, commute l i]
  omega

/-- K is the outside basis minus w,z,x and U is that basis minus w.
If stored row k fails the triple test then the other failures are
exactly its symbol class, computed without knowing the query pair. -/
theorem oneClass (sub : Sub K U) (a : up M U i) (p : up M U w)
    (b : ¬ up M U k) (c : ¬ up M U l)
    (live : up M (add w K) k) (fail : ¬ up M (add j (add i K)) k) :
    up M (add j (add i K)) l ↔ up M (add k (add w K)) l := by
  have base : up M K k := Rank.smaller (fun _ h => .inr h) live
  have free : up M (add k K) i :=
    Rank.smaller (fun _ h => .inr h) (outside sub a b c)
  have rise : up M (add i K) k := by
    have := M.step i K
    unfold up at *
    rw [commute k i]
    omega
  rw [unchanged sub p b c, ← unchanged sub a b c]
  have sig := RowSplit.different M (add i K) (i := j) (j := k)
  have jr : up M (add i K) j := by
    have := M.step j (add k (add i K))
    unfold up at *
    rw [commute j k] at this
    omega
  have same := Classical.byContradiction (fun ne => fail ((sig jr rise).mp ne))
  exact Iff.of_eq (congrFun same l)

theorem nearest {v : α → Nat → β} {q a b : α} {d : Nat}
    (hit : first v q b d) (best : beats v q a b) :
    first v q a d ∨ first v a b d := by
  have prev (t : Nat) (lt : t < d) : v q t = v a t :=
    best t (fun u h => hit.2 u (by omega)) t (Nat.le_refl _)
  by_cases e : v q d = v a d
  · exact .inr ⟨fun h => hit.1 (e.trans h),fun t l => (prev t l).symm.trans (hit.2 t l)⟩
  · exact .inl ⟨e,prev⟩

/-- A query and a stored row have different symbols exactly on
successful completions. The query symbol can be empty. -/
theorem query {stored : Mask α} (sub : Sub K U) (a : up M U i) (p : up M U w)
    (inside : ∀ l, stored l → ¬ up M U l)
    (live : up M (add w K) k) (mem : stored k) :
    (fun l => stored l ∧ ¬ up M (add j (add i K)) l) ≠
      (fun l => stored l ∧ ¬ up M (add k (add w K)) l) ↔
    up M (add j (add i K)) k := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro fail
    apply ne
    funext l
    by_cases h : stored l
    · simp only [oneClass sub a p (inside k mem) (inside l h) live fail]
    · simp [h]
  · intro yes eq
    have no : ¬ up M (add k (add w K)) k := by
      have e : add k (add k (add w K)) = add k (add w K) := by funext y; simp [add]
      simp [up,e]
    have h := congrFun eq k
    simp [mem,yes,no] at h

/-- Three different children cannot all lie in the two unqueried parts. -/
theorem pivot {a b c u v : α} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (a ≠ u ∧ a ≠ v) ∨ (b ≠ u ∧ b ≠ v) ∨ (c ≠ u ∧ c ≠ v) := by grind

/-- Every vertex in a split sees a vertex in another child. Summing
cross degrees gives twice the number of cross pairs. The mixed
queries and the internal pivot rows fit in the same budget. -/
theorem budget (size cross internal other : Nat)
    (pay : size ≤ 2*cross) (work : internal ≤ 2*cross) :
    size + internal + min cross (size*other) ≤ 5*cross := by omega

end LinearMatroid.TripleTable
