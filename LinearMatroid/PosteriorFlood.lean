import LinearMatroid.UnseenFlood

namespace LinearMatroid.PosteriorFlood

/-- A posterior mean barrier, in unnormalised form. Each marked node
is the first crossing in its subtree. Children need not be equiprobable. -/
inductive Cut (level : Rat) : Rat → Rat → Rat → Prop
  | stop (mass load : Rat) (hit : level * mass ≤ load) :
      Cut level mass load mass
  | skip (mass load : Rat) (nn : 0 ≤ load) :
      Cut level mass load 0
  | branch {m n a b x y : Rat} (l : Cut level m a x) (r : Cut level n b y) :
      Cut level (m+n) (a+b) (x+y)

theorem crossing {level m a x : Rat} (t : Cut level m a x) :
    level * x ≤ a := by
  induction t with
  | stop _ _ h => exact h
  | skip _ _ h => simpa
  | branch _ _ l r => rw [Rat.mul_add]; grind

/-- If the posterior mean given admission exceeds the unconditional
mean by a large factor, admission must have small posterior mass. -/
theorem rare (a b p D : Rat) (nonneg : 0 ≤ p) (pos : 0 < a)
    (budget : p*b ≤ a) (lift : D*a ≤ b) : p*D ≤ 1 := by
  have := Rat.mul_le_mul_of_nonneg_left lift nonneg
  apply Rat.le_of_mul_le_mul_right _ pos
  grind

/-- Discounted recurrence for the cost of the preceding messages. -/
theorem discount (r d : Nat → Rat) (rho a : Rat) (lo : 0 ≤ rho)
    (hi : rho ≤ 1/2) (nn : 0 ≤ a) (k : Nat)
    (step : ∀ i, i < k → r (i+1) ≤ rho*r i + a + d i) :
    r k ≤ rho^k*r 0 + 2*a +
      ((List.range k).map (fun i => rho^(k-1-i) * d i)).sum := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    specialize ih (fun i h => step i (by omega))
    have h := Rat.mul_le_mul_of_nonneg_left ih lo
    have lim := Rat.mul_le_mul_of_nonneg_right hi nn
    specialize step k (by omega)
    rw [List.range_succ,List.map_append,List.sum_append]
    have shift (xs : List Nat) (hx : ∀ i ∈ xs, i < k) :
        (xs.map (fun i => rho^(k-i)*d i)).sum =
        rho * (xs.map (fun i => rho^(k-1-i)*d i)).sum := by
      induction xs with
      | nil => simp
      | cons i xs sub =>
        have lt := hx i (by simp)
        specialize sub (fun j hj => hx j (by simp [hj]))
        simp only [List.map_cons,List.sum_cons]
        rw [sub,Rat.mul_add,show k-i = k-1-i+1 by omega,Rat.pow_succ]
        grind
    simp only [Nat.add_sub_cancel,List.map_singleton,List.sum_singleton,
      Nat.sub_self,Rat.pow_zero,Rat.one_mul]
    rw [shift _ (fun i hi => List.mem_range.mp hi),Rat.pow_succ]
    grind

end LinearMatroid.PosteriorFlood

namespace LinearMatroid.PosteriorFlood

/-- After clearing denominators, n, cover, skips and patches use the
same units. The discounted excess D is at most c*n. -/
theorem smallError (n cover skips patches D c Q : Nat)
    (sc : c ≤ 4*Q) (pos : 1 ≤ Q)
    (excess : D ≤ c*n) (rareSkips : 2^24*skips ≤ n)
    (edits : patches ≤ 2*(cover+skips))
    (last : 2^28*Q*cover ≤ 16*Q*n + 16*n + 2*c*patches + D) :
    2^16*(cover+skips) ≤ n := by
  have h := Nat.mul_le_mul_left Q edits
  have j := Nat.mul_le_mul_left Q rareSkips
  have a := Nat.mul_le_mul_right n sc
  have b := Nat.mul_le_mul_right patches sc
  have e := Nat.mul_le_mul_right n pos
  rw [Nat.mul_left_comm Q 2,Nat.mul_add] at h
  rw [Nat.mul_left_comm Q (2^24)] at j
  rw [Nat.mul_assoc 4] at a b
  rw [Nat.mul_assoc (2^28),Nat.mul_assoc 16,Nat.mul_assoc 2] at last
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm Q (2^16),Nat.mul_add]
  omega

/-- Square repair at rate 1/128. Sizes and costs can be scaled by
common denominators. -/
theorem repair (n misses errors children : Nat)
    (small : 2^16*misses ≤ n) (pair : errors ≤ 2*misses)
    (volume : 128*children ≤ 2*n + 128*256*errors) :
    128*children ≤ 3*n := by omega

end LinearMatroid.PosteriorFlood

namespace LinearMatroid.PosteriorFlood

/-- Two counters are simultaneously large on the tail. Pay the excess
over the baseline using only the surprisal on that tail. -/
theorem tailCharge (p t q d info surprisal : Rat) (pt : t ≤ p)
    (nt : 0 ≤ t) (large : 2 ≤ q)
    (bound : info ≤ p*(2+d+q) + t*(3+surprisal-q)) :
    info - p*(d+4+q) ≤ t*surprisal := by
  have := Rat.mul_le_mul_of_nonneg_left large nt
  grind

end LinearMatroid.PosteriorFlood
