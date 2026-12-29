import LinearMatroid.ForecastDeadlines

/-! Posterior median probes. Counts of worlds are unnormalised.
A probe compares an actual slot with a median. Its upper branch is
the one on which a harder lower bound earns a bit. -/
namespace LinearMatroid.SignedMedian

/-- True forecasts above the median predict the upper branch. -/
theorem predicts {d a p : Nat} (valid : d ≤ a) (hard : p < d) : p < a := by omega

/-- Failure to certify a true lower bound means it beat all the
successful probes. This includes catching equality by insertion. -/
theorem gains {d : Nat} (pivots : List Nat)
    (miss : ∀ p ∈ pivots, ¬ d ≤ p) :
    (pivots.filter (fun p => p < d)).length = pivots.length := by
  rw [List.filter_eq_self.mpr]
  intro p hp
  exact decide_eq_true (Nat.lt_of_not_ge (miss p hp))

/-- In the high branch H, hard mass doubles. In the other branches
it dies. Ordinary mass stays unchanged. -/
theorem bet (N H hard ordinary : Nat) (median : 2*H ≤ N) :
    H*(ordinary+2*hard) + (N-H)*ordinary ≤ N*(ordinary+hard) := by
  have h : H ≤ N := by omega
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add]
  have := Nat.mul_le_mul_right hard median
  have := Nat.mul_le_mul_right ordinary h
  simp only [Nat.mul_left_comm, Nat.mul_comm] at *
  omega

/-- L and H count strict lower and upper branches. On equality
we finish, on lower we repeat, on upper we use one success.
The potential is twice the remaining number of successes. -/
theorem work (N L H b : Nat) (lo : 2*L ≤ N) (hi : 2*H ≤ N) :
    N + L*(2*(b+1)) + H*(2*b) ≤ N*(2*(b+1)) := by
  have h := Nat.mul_le_mul_right (2*b) (show L+H ≤ N by omega)
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_two] at *
  omega

/-- A complete search with integer prior multiplicities. Cost counts
ternary tests over all worlds. Zero-weight branches can be dropped. -/
inductive Search : Nat → Nat → Nat → Prop
  | stop (N b) : Search N b 0
  | step {N L H b left right} (lo : 2*L ≤ N) (hi : 2*H ≤ N)
      (l : Search L (b+1) left) (r : Search H b right) :
      Search N (b+1) (N+left+right)

theorem cost {N b t} (s : Search N b t) : t ≤ N*(2*b) := by
  induction s with
  | stop => omega
  | step lo hi _ _ il ir =>
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left il _) ir) (work _ _ _ _ lo hi)

/-- Linear tangent below the exponential, for averaging without logs. -/
theorem tangent (k c : Nat) : k*2^c ≤ c*2^c + 2^k := by
  by_cases h : k ≤ c
  · exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ k by omega)
  rw [Nat.add_mul, Nat.pow_add, Nat.mul_comm (2^c)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := j)))) _

/-- C-bit menu. Sum of terminal masses, in units of the mass of
one initial record, bounds the rewards to the true records. -/
theorem average (leaves : List Nat) (c : Nat)
    (fair : (leaves.map (fun k => 2^k)).sum ≤ leaves.length * 2^c) :
    leaves.sum ≤ leaves.length * (c+1) := by
  have h : leaves.sum * 2^c ≤ leaves.length * (c*2^c) +
      (leaves.map (fun k => 2^k)).sum := by
    clear fair
    induction leaves with
    | nil => simp
    | cons k ks ih =>
      simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have := tangent k c
      omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^c by exact Nat.pow_pos (by decide))
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  omega

/-- The ratio (4/3)^tests / 2^successes is fair or better.
L is the number of worlds in which neither success nor equality
occurs, with all denominators cleared. -/
theorem clock (N L : Nat) (low : 2*L ≤ N) :
    8*L + 4*(N-L) ≤ 6*N := by omega

/-- Even if every search uses its entire allowance of successes,
reaching 12q tests with at most 2q successes costs 2q bits. -/
theorem cap (q s : Nat) (hs : s ≤ 2*q) :
    2^(2*q) * 2^s * 3^(12*q) ≤ 4^(12*q) := by
  rw [← Nat.pow_add]
  have h : 2*q+s ≤ 4*q := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- The list gives the rewards in bits of any chosen surviving
witness in each world, possibly chosen at the end. Group lower
and equality together as losses for the bettors. Free public
branching and record deletion may decrease available mass. -/
inductive Book : Nat → List Nat → Prop
  | leaf {w ks} (ok : ∀ k ∈ ks, 2^k ≤ w) : Book w ks
  | thin {w v ks} (h : v ≤ w) (next : Book v ks) : Book w ks
  | test {a d : Nat} {hi rest : List Nat} (median : hi.length ≤ rest.length)
      (won : Book (a+2*d) hi) (lost : Book a rest) : Book (a+d) (hi ++ rest)

theorem fair {w ks} (ledger : Book w ks) :
    (ks.map (fun k => 2^k)).sum ≤ ks.length * w := by
  induction ledger with
  | @leaf z ws ok =>
    induction ws with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have := ok k (by simp)
      specialize ih (fun x hx => ok x (by simp [hx]))
      omega
  | thin h _ ih => exact Nat.le_trans ih (Nat.mul_le_mul_left _ h)
  | @test a d hi rest median _ _ il ir =>
    rw [List.map_append,List.sum_append,List.length_append]
    have h := bet (hi.length+rest.length) hi.length d a (by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact Nat.le_trans (Nat.add_le_add il ir) h

theorem worstPlan {c : Nat} {ks : List Nat} (ledger : Book (2^c) ks) :
    ks.sum ≤ ks.length * (c+1) := average ks c (fair ledger)

end LinearMatroid.SignedMedian
