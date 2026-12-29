import LinearMatroid.ForestLists
import LinearMatroid.ForecastChain
import LinearMatroid.JointForest
import LinearMatroid.SplitCode

/-! Deterministic anchors for exact splitting. Forecast one common
rank per large gap component, chosen after seeing the chain. -/
namespace LinearMatroid.GapForecast
open SealForest
variable {α : Type}

/-- The representative need not have arrived yet. -/
theorem earlier (rank : α → Nat) (x y : α) (past final : List α)
    (grow : past ⊆ final)
    (same : ∀ a ∈ final, rank a < rank x ↔ rank a < rank y) :
    (past.filter (fun a => decide (rank a < rank x))) =
      past.filter (fun a => decide (rank a < rank y)) := by
  apply List.filter_congr
  intro a ha
  simp [same a (grow ha)]

/-- Decode components by endpoint multiplicities. Number the
components in gap order, breaking ties inside an open gap freely. -/
theorem retrospective [DecidableEq α] (block rank : α → Nat) (V : List α)
    (nd : V.Nodup) (E F : List (α × α))
    (endsE : ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V)
    (endsF : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (internal : ∀ e ∈ E, block e.1 = block e.2)
    (ordered : ∀ e ∈ F, block e.1 ≤ block e.2)
    (left : (F.map Prod.fst).Perm (E.map Prod.fst))
    (right : (F.map Prod.snd).Perm (E.map Prod.snd))
    (acyclicE : Acyclic E)
    (spans : ∀ x ∈ V, ∀ y ∈ V, block x = block y → Reach E x y)
    (acyclicF : Acyclic F) (final : List α)
    (gaps : ∀ x ∈ V, ∀ y ∈ V, block x = block y →
      ∀ a ∈ final, rank a < rank x ↔ rank a < rank y)
    (x y : α) (hx : x ∈ V) (hy : y ∈ V) (rep : Reach F x y)
    (past : List α) (grow : past ⊆ final) :
    (past.filter (fun a => decide (rank a < rank x))).length =
      (past.filter (fun a => decide (rank a < rank y))).length := by
  have eq := (blocks_recovered block V nd E F endsE endsF internal ordered
    left right acyclicE spans acyclicF x hx y hy).mp rep
  rw [earlier rank x y past final grow (gaps x hx y hy eq)]

theorem shrink {W n h w : Nat} (run : ForecastChain.Ledger 144 W n h w)
    (cap : W ≤ 2^(17*n)) (alive : (2^144)^h ≤ w) :
    8*h ≤ n := by
  have a := ForecastChain.limit run cap alive
  omega

theorem halve (w x y z : Nat) (a : 4*x ≤ 3*w) (b : 4*y ≤ 3*x)
    (c : 4*z ≤ 3*y) : 2*z ≤ w := by omega

/-- A common denominator clears all mass fractions. Convert the
two phase bounds to the ceiling-log inequality with no rounding loss. -/
theorem credit (m ell c next r p W w V v : Nat)
    (old : W ≤ 2^c*w) (positive : 0 < v) (subset : v ≤ V)
    (minimal : ∀ j, V ≤ 2^j*v → next ≤ j)
    (population : 2^(p/3)*V ≤ 2^m*W)
    (witness : 2^(64*ell*r)*w ≤ 2^((23+ell)*m)*v) :
    next + 64*ell*r + p/3 ≤ c + (24+ell)*m := by
  let gain := 64*ell*r + p/3
  let cap := c + (24+ell)*m
  have eq : cap = m + c + (23+ell)*m := by
    unfold cap
    simp only [Nat.add_mul]
    omega
  have combined : 2^gain * V ≤ 2^cap * v := by
    unfold gain
    rw [Nat.pow_add, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ population)
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ old))
    rw [eq, Nat.pow_add, Nat.pow_add,
      Nat.mul_assoc _ _ v, Nat.mul_assoc (2^m)]
    rw [Nat.mul_left_comm (2^(64*ell*r)), Nat.mul_left_comm (2^(64*ell*r))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ witness)
  have small : gain ≤ cap := by
    have h := Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left _ subset) combined) positive
    exact Nat.not_lt.mp fun lt => Nat.not_lt.mpr h (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)
  have red : V ≤ 2^(cap-gain)*v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos gain)
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le small]
    exact combined
  have := minimal _ red
  unfold gain cap at *
  omega

/-- Units are log-weight credits. Each step charges m times
the global double log, and one unit per group of three probes. -/
inductive Run (ell : Nat) : Nat → Nat → Nat → Nat → Prop
  | done (q c : Nat) : Run ell q c 0 0
  | step {q c m r p next volume probes : Nat}
      (nonempty : 0 < m) (pending : m ≤ q)
      (paid : next + 64*ell*r + p/3 ≤ c + (24+ell)*m)
      (rest : Run ell (q-m+r) next volume probes) :
      Run ell q c (m+volume) (p+probes)

theorem total {ell n h volume probes : Nat} (pos : 1 ≤ ell)
    (run : Run ell n h volume probes) :
    ell*volume + probes ≤ 3*(h + 64*ell*n) := by
  induction run with
  | done => simp
  | @step q c m r p next volume probes nonempty pending paid _ ih =>
    have := Nat.mul_le_mul_right m pos
    rw [Nat.mul_add (64*ell), Nat.mul_sub] at ih
    rw [Nat.add_mul] at paid
    rw [Nat.mul_add]
    have hp := Nat.mul_le_mul_left (64*ell) pending
    rw [Nat.mul_assoc 64 ell m] at ih hp
      <;> omega

end LinearMatroid.GapForecast
