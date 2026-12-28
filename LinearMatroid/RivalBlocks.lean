import Std

/-! External exchange witnesses and the price of a fixed shift layout. -/
namespace LinearMatroid.RivalBlocks

/-- Positions in the target block, including repeated sources. If each
target has fewer than b intermediate labels, targets b positions apart
cannot have a backwards edge. -/
theorem separated {V : Type} (edge : V → V → Prop) (x y : Nat → V)
    (pos : Nat → Nat) (m b : Nat)
    (ordered : ∀ i j, i < j → j < m → pos i < pos j)
    (thin : ∀ i j, i < j → j < m → edge (x j) (y i) → pos j < pos i + b)
    (i j : Nat) (lt : i < j) (last : j < m) (gap : i+b ≤ j) :
    ¬edge (x j) (y i) := by
  intro e
  have h : ∀ t, i ≤ t → t < m → pos i + t ≤ pos t + i := by
    intro t
    induction t with
    | zero => intro _ _; have : i = 0 := (by omega); subst i; omega
    | succ t ih =>
      intro a c
      by_cases eq : i = t+1
      · subst i; omega
      have := ih (by omega) (by omega)
      have := ordered t (t+1) (by omega) c
      omega
  have := h j (by omega) last
  have := thin i j lt last e
  omega

/-- The subsequence with indices 0,b,...,kb witnesses excess width
whenever the list has more than kb entries. -/
theorem charge {V : Type} (edge : V → V → Prop) (x y : Nat → V)
    (pos : Nat → Nat) (m b k : Nat) (hb : 0 < b)
    (ordered : ∀ i j, i < j → j < m → pos i < pos j)
    (thin : ∀ i j, i < j → j < m → edge (x j) (y i) → pos j < pos i + b)
    (width : ∀ f : Nat → Nat, (∀ i, i ≤ k → f i < m) →
      (∀ i j, i < j → j ≤ k → f i < f j) →
      ∃ i j, i < j ∧ j ≤ k ∧ edge (x (f j)) (y (f i))) :
    m ≤ k*b := by
  apply Classical.byContradiction
  intro h
  have fit : ∀ i, i ≤ k → i*b < m := fun i le =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b le) (by omega)
  have inc : ∀ i j, i < j → i*b < j*b := fun _ _ lt =>
    Nat.mul_lt_mul_of_pos_right lt hb
  obtain ⟨i,j,lt,le,e⟩ := width (fun i => i*b) fit (fun i j l _ => inc i j l)
  have gap := Nat.mul_le_mul_right b (show i+1 ≤ j from lt)
  rw [Nat.succ_mul] at gap
  exact separated edge x y pos m b ordered thin _ _ (inc i j lt) (fit j le) gap e

/-- Split the covering mass at a nonlocal pair into internal,
thin external and useful external contributions in common units. -/
theorem budget (unit internal thin good : Nat)
    (cover : unit ≤ internal + thin + good)
    (outside : 2 * internal ≤ unit)
    (few : 4 * thin ≤ unit) :
    unit ≤ 4 * good := by omega

/-- Any key separating the last nonlocal rival separates all of them.
Local arcs instead use the monotonicity and tie break of the proxy. -/
theorem guard {V : Type} (cost proxy : V → Nat) (y last : V)
    (incoming near : V → Prop)
    (cheaper : ∀ x, proxy x ≤ cost x)
    (fixed : ∀ x, incoming x → near x → proxy x < proxy y)
    (latest : ∀ x, incoming x → ¬near x → cost x ≤ cost last)
    (sampled : cost last < proxy y) :
    ∀ x, incoming x → proxy x < proxy y := by
  intro x h
  by_cases p : near x
  · exact fixed x h p
  exact Nat.lt_of_le_of_lt (Nat.le_trans (cheaper x) (latest x h p)) sampled

/-- At block size 8kK, the outside pairs consume at most half the
required mass. K is an integer upper bound on load. -/
theorem shifts (s k K : Nat) (hk : 0 < k) (hK : 0 < K)
    (bound : s * (8*k*K) ≤ 2*K*((8*k*K)^2 + 2*k*s)) :
    s ≤ 32*k*K^2 := by
  have hp : 0 < 4*k*K := Nat.mul_pos (Nat.mul_pos (by decide) hk) hK
  apply Nat.le_of_mul_le_mul_left _ hp
  have id : s*(8*k*K) = 4*k*K*s + 2*K*(2*k*s) := by grind
  have eq : 2*K*((8*k*K)^2 + 2*k*s) = 4*k*K*(32*k*K^2) + 2*K*(2*k*s) := by grind
  rw [id, eq] at bound
  exact Nat.le_of_add_le_add_right bound

end LinearMatroid.RivalBlocks
