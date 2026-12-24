import Std

/-! Locating only a hidden subsequence. Markers delimit open gaps of
small mass. A successful long probe rules out an earlier insertion
in the same block of true ranks. -/
namespace LinearMatroid.HiddenChain

theorem boost (mass gap factor : Nat) (small : factor*gap ≤ mass) :
    mass - gap + factor*gap ≤ 2*mass := by omega

theorem ticket (b n h d : Nat)
    (bounded : (2^b)^d ≤ 2^n * 2^h) : b*d ≤ n+h := by
  rw [← Nat.pow_mul, ← Nat.pow_add] at bounded
  exact Nat.le_of_not_gt fun z => Nat.not_lt_of_ge bounded (Nat.pow_lt_pow_right (by decide) z)

/-- The true advice's marker forecast is the number of chain labels
through its latest retained predecessor. -/
theorem charge (lo actual hi forecast : Nat)
    (bracket : lo ≤ actual ∧ actual < hi) (truth : forecast ≤ actual)
    (bad : lo < forecast) : lo < forecast ∧ forecast < hi := by omega

/-- All ranks are zero based. If the earlier processed label was
cheaper, its chain position would force the forecast too far right. -/
theorem backwards (a b pos forecast marker slot g : Nat)
    (block : b < a + g)
    (anchor : a < b → pos < forecast)
    (spacing : a < b → slot + a ≤ pos + b)
    (good : forecast ≤ marker) (far : marker + g < slot) :
    b ≤ a := by omega

structure Hit where
  rank : Nat
  time : Nat
  pos : Nat
  forecast : Nat
  marker : Nat
  slot : Nat

/-- Any retained good hits, listed in true order in one block,
form a decreasing subsequence of insertion times. -/
theorem decreasing (hits : List Hit) (g : Nat)
    (sorted : hits.Pairwise (fun a b => a.rank < b.rank ∧ b.rank < a.rank+g ∧
      a.time ≠ b.time ∧ (a.time < b.time →
        a.pos < b.forecast ∧ b.slot + a.rank ≤ a.pos + b.rank)))
    (ok : ∀ b ∈ hits, b.forecast ≤ b.marker ∧ b.marker + g < b.slot) :
    (hits.map Hit.time).Pairwise (· > ·) := by
  rw [List.pairwise_map]
  induction hits with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.pairwise_cons] at sorted ⊢
    refine ⟨?_,ih sorted.2 (fun b h => ok b (by simp [h]))⟩
    intro b h
    have u := sorted.1 b h
    have v := ok b (by simp [h])
    change a.time > b.time
    apply Nat.lt_of_not_ge
    intro e
    have w := u.2.2.2 (by omega)
    omega

/-- Band t has scale K·16^t with K = q². Counts are scaled by
a common probability denominator. The radius tail is 2^(-t-1). -/
theorem band (attempts successes q t n : Nat)
    (coin : attempts ≤ 2^(t+1)*successes)
    (lds : q * 4^t * successes ≤ 12*n) :
    q * 2^t * attempts ≤ 24*n := by
  have h := Nat.mul_le_mul_left (q*2^t) coin
  have e : 2^t * 2^(t+1) = 2 * 4^t := by
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_pow]
    rw [Nat.mul_comm]
  rw [← Nat.mul_assoc, Nat.mul_assoc q (2^t) (2^(t+1)), e, Nat.mul_left_comm q,
      Nat.mul_assoc 2] at h
  omega

theorem tail (a : Nat → Nat) (q n m : Nat)
    (bound : ∀ t, q * 2^t * a t ≤ 24*n) :
    q * ((List.range m).map a).sum ≤ 48*n := by
  suffices ∀ k, q * 2^k * ((List.range m).map (fun i => a (k+i))).sum ≤ 48*n by
    simpa using this 0
  induction m with
  | zero => simp
  | succ m ih =>
    intro k
    have h := ih (k+1)
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        Nat.mul_add]
    have e : (fun i => a (k+i)) ∘ Nat.succ = (fun i => a (k+1+i)) := by
      funext i; simp only [Function.comp_apply]; congr 1; omega
    rw [e, Nat.add_zero]
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (q * 2^k),
        Nat.mul_assoc] at h
    have := bound k
    omega

end LinearMatroid.HiddenChain
