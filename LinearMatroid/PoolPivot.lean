import LinearMatroid.LocalTransfer

/-! Public progress by contracting the whole layer witness. The stock of
hidden rows lives only in the proof. -/
namespace LinearMatroid.PoolPivot
open Freeze HiddenFrame
variable {α : Type}

/-- In the dual query, Y is expensive and W is everything not certified
cheap. An untouched layer B spans every uncollected row of W. Thus any
successful deletion T can be restricted to the collected list Q even
when the test is strengthened from Y to W. -/
theorem layer (D : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (Y W B Q T : Mask α) (x : α)
    (paid : Sub Q Y) (safe : Sub Y W)
    (found : Sub B Q) (clean : ∀ i, B i → ¬ T i)
    (finish : ∀ i, W i → ¬ Q i → Sp D B i)
    (test : ¬ Sp D (fun i => Y i ∧ ¬ T i) x) :
    ¬ Sp D (fun i => W i ∧ ¬ (T i ∧ Q i)) x := by
  let U : Mask α := fun i => Y i ∧ ¬ T i
  let V : Mask α := fun i => W i ∧ ¬ (T i ∧ Q i)
  have sub : Sub U V := fun i h => ⟨safe i h.1, fun p => h.2 p.1⟩
  have low : Sub B U := fun i h => ⟨paid i (found i h), clean i h⟩
  have same : D.r V = D.r U := by
    have h := LocalTransfer.covered D xs full U (fun i => W i ∧ ¬ Q i)
      (fun i e => up (finish i e.1 e.2) low)
    rw [show join U (fun i => W i ∧ ¬ Q i) = V by
          funext i; unfold join U V; grind [Sub]] at h
    exact h
  have le := LaminarScreen.rankMono D xs full
    (U := add x U) (V := add x V) (fun i h => h.imp_right (sub i))
  intro fail
  apply test
  change D.r (add x V) ≤ D.r V at fail
  change D.r (add x U) ≤ D.r U
  omega

/-- A failed allowed test either spends quotient defect or the layer
output Q catches a still outstanding hidden row. U already contains
every row removed by previous steps. -/
theorem progress (M N : Rank α) (U T H Q : Mask α) (x : α)
    (fail : ¬ Sp M (join U T) x)
    (hidden : Sp N (join U T) x)
    (layers : Sp M (join (join U T) H) x →
      Sp M (join (join U T) (fun b => H b ∧ Q b)) x) :
    (M.r (join (join U T) H) + N.r (add x (join (join U T) H)) + 1 ≤
      M.r (add x (join (join U T) H)) + N.r (join (join U T) H)) ∨
    ∃ b, H b ∧ Q b ∧ ¬ U b := by
  by_cases s : Sp M (join (join U T) H) x
  · right
    apply Classical.byContradiction
    intro h
    exact fail (up (layers s) (by unfold Sub join at *; grind))
  · exact .inl (HiddenFrame.charge M N _ x s (up hidden (fun _ a => .inl a)))

/-- Charged events can be separated by any number of row hits. -/
theorem accumulate (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (V W : Mask α) (x : α) (n : Nat)
    (prev : N.r V + n ≤ M.r V) (sub : Sub V W)
    (inc : M.r W + N.r (add x W) + 1 ≤ M.r (add x W) + N.r W) :
    N.r (add x W) + (n+1) ≤ M.r (add x W) := by
  have := monotone M N xs full quot sub
  omega

/-- Potential accounting along an entire run. The last index counts
unremoved witness rows. -/
inductive Run (k : Nat) : Nat → Nat → Nat → Prop where
  | start : Run k 0 0 0
  | spend {n d h j} : Run k n d h → j ≤ h+k → Run k (n+1) (d+1) j
  | hit {n d h j} : Run k n d h → j < h → Run k (n+1) d j

theorem bound {n d h k : Nat} (r : Run k n d h) : n+h ≤ d*(k+1) := by
  induction r with
  | start => simp
  | spend => rw [Nat.add_mul, Nat.one_mul]; omega
  | hit => omega

/-- Dual rank on the expensive rows is the marginal rank of the pool
plus the tested column, even if the pool has huge total rank. -/
theorem queryRank (rows cheap expensive pool combined : Nat)
    (split : rows = cheap+expensive) (indep : cheap ≤ combined)
    (incl : pool ≤ combined) (top : combined ≤ rows) :
    expensive + (combined - pool) - (rows - pool) = combined - cheap := by omega

end LinearMatroid.PoolPivot
