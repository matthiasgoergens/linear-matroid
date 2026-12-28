import LinearMatroid.ConeDeletion

/-! Picking a different common erasure in each round. All surviving
witnesses must avoid the failed blocks of every earlier visit. -/
namespace LinearMatroid.CommonErasure
open Classical LocalOrder
noncomputable section
variable {V B : Type}

/-- Boosting an unresolved fraction at most 1/F, or eliminating at least
1/F on a failed comparison. Scale both inequalities to integers. -/
theorem boost (f w mass : Nat) (small : f * mass ≤ w) :
    w + f * mass ≤ 2 * w := by omega

theorem discard (f w mass : Nat) (part : mass ≤ w) (large : w ≤ f * mass) :
    f * (w - mass) + w ≤ f * w := by
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left f part
  omega

/-- Each output consumes at most t visits. A target outside the
output consumes fewer than t. -/
theorem visits (t n rounds hits out g slack : Nat)
    (lo : rounds * g ≤ hits + rounds * (out + slack))
    (hi : hits ≤ n * t) :
    rounds * g ≤ rounds * (out + slack) + n * t := by omega

theorem separate (prior : List V) (block : B → Mask V)
    (used later : List B)
    (avoid : ∀ b ∈ used, (∃ y ∈ prior, block b y) → b ∉ later) :
    ∀ b ∈ used.filter (fun b => decide (∃ y ∈ prior, block b y)), b ∉ later := by
  intro b m
  obtain ⟨h,u⟩ := List.mem_filter.mp m
  exact avoid b h (of_decide_eq_true u)

/-- A successful trial can use its own erasure. The mark experiment
removes the union of all erasures, so it pays only once per round. -/
theorem promote (M : Rank V) (prior : List V) (x : V) (A F Z : Mask V)
    (blocks : List B) (block : B → Mask V)
    (live : A x)
    (cut : M.r (fun y => ¬F y) < M.r (add x (fun y => ¬F y)))
    (cover : ∀ y ∈ prior, F y → Z y ∨ ∃ b ∈ blocks, block b y)
    (gone : ∀ y, Z y → ¬A y)
    (marks : ∀ b ∈ blocks, (∃ y ∈ prior, block b y) → ∀ y, block b y → ¬A y) :
    takeItem M A x prior := by
  apply ConeDeletion.promote M _ F x prior live _ cut
  intro y a h
  obtain z|⟨b,m,v⟩ := cover y a h
  · exact gone y z
  · exact marks b m ⟨y,a,v⟩ y v

/-- Allow targets themselves to be erased. Count the missed promotions
on both sides of the ledger, without an independence assumption. -/
theorem price (lost hits size cost : Nat)
    (many : lost * size ≤ 2 * hits)
    (rank : hits ≤ cost) : lost * size ≤ 2 * cost := by omega

end
end LinearMatroid.CommonErasure

namespace LinearMatroid.CommonErasure

/-- A run tracks any record still present. The indices count completed
pairs, retries, flags on this record and total remaining weight. -/
inductive Run (f c : Nat) : Nat → Nat → Nat → Nat → Prop
  | start {w} : 1 ≤ w → w ≤ 2^c → Run f c 0 0 0 w
  | pair {p r a w v j} : Run f c p r a w → v ≤ 2*w →
      f^j * f^a ≤ v → Run f c (p+1) r (a+j) v
  | retry {p r a w v} : Run f c p r a w → f*v + w ≤ f*w →
      f^a ≤ v → Run f c p (r+1) a v

theorem potential {f c p r a w : Nat} (pos : 0 < f) (run : Run f c p r a w) :
    w * (f+1)^r ≤ 2^(c+p) * f^r := by
  induction run with
  | start _ le => simpa using le
  | @pair p r a w v j _ le _ ih =>
    rw [← Nat.add_assoc, Nat.pow_succ]
    calc
      _ ≤ 2*w * (f+1)^r := Nat.mul_le_mul_right _ le
      _ = 2 * (w * (f+1)^r) := by rw [Nat.mul_assoc]
      _ ≤ 2 * (2^(c+p) * f^r) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl
  | @retry p r a w v _ le _ ih =>
    have h : v ≤ w := by
      exact Nat.le_of_mul_le_mul_left (by omega : f*v ≤ f*w) (by omega)
    have step : v*(f+1) ≤ w*f := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm v f,Nat.mul_comm w f]
      omega
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = v*(f+1) * (f+1)^r := by ac_rfl
      _ ≤ w*f * (f+1)^r := Nat.mul_le_mul_right _ step
      _ = w*(f+1)^r * f := by ac_rfl
      _ ≤ (2^(c+p) * f^r)*f := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem gain (f i : Nat) :
    (f+i)*f^i ≤ f*(f+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc f ((f+1)^i)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (f+1) ih)
    rw [← Nat.add_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_add ((f+i)*f^i),
      Nat.mul_one,Nat.mul_assoc]
    have h : f^i*f ≤ (f+i)*f^i := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem bounds {b c p r a w : Nat} (run : Run (2^b) c p r a w) :
    b*a ≤ c+p ∧ r < (2^b)*(c+p+1) := by
  generalize eq : (2:Nat)^b = f at *
  have pos : 0 < f := eq ▸ Nat.pow_pos (by decide)
  have low : f^a ≤ w := by
    cases run with
    | start h _ => simpa using h
    | pair _ _ h => rw [Nat.pow_add,Nat.mul_comm]; exact h
    | retry _ _ h => exact h
  have h := potential pos run
  have small : w*f^r ≤ 2^(c+p)*f^r :=
    Nat.le_trans (Nat.mul_le_mul_left w (Nat.pow_le_pow_left (by omega) r)) h
  constructor
  · have hi := Nat.le_trans low (Nat.le_of_mul_le_mul_right small (Nat.pow_pos pos))
    rw [← eq, ← Nat.pow_mul] at hi
    exact Nat.le_of_not_gt fun e => Nat.not_lt_of_ge hi (Nat.pow_lt_pow_right (by decide) e)
  · have aux : 2*f^f ≤ (f+1)^f := by
      apply Nat.le_of_mul_le_mul_left _ pos
      rw [← Nat.mul_assoc,Nat.mul_two]
      exact gain f f
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le bad
    have big := Nat.mul_le_mul_right (f^k) (Nat.pow_le_pow_left aux (c+p+1))
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,Nat.mul_assoc,
      ← Nat.pow_add, ← hk] at big
    have cmp : f^k ≤ (f+1)^k := Nat.pow_le_pow_left (by omega) _
    have up := Nat.le_trans big (Nat.mul_le_mul_left _ cmp)
    rw [← Nat.pow_add, ← hk] at up
    have one : 1 ≤ w := Nat.le_trans (Nat.pow_pos pos) low
    have u := Nat.le_trans up (Nat.le_trans (Nat.le_mul_of_pos_left _ one) h)
    exact Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right u (Nat.pow_pos pos))
      (Nat.pow_lt_pow_right (by decide) (by omega))

end LinearMatroid.CommonErasure
