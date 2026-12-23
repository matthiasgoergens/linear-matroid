import LinearMatroid.Cover

/-! A limitation of rejection-only covers. No independence between tests
is assumed. The rank estimates for the binary examples are proved on paper. -/
namespace LinearMatroid
open Classical
noncomputable section
variable {α : Type}

def rejected (q : Test α) : Mask α := fun x => q.domain x ∧ ¬q.keep x

theorem rejection_bound (M : Rank α) (q : Test α) (xs : List α)
    (ok : Sound M q xs) :
    sizeOfMask (rejected q) xs + M.r (seen q.domain xs) ≤ sizeOfMask q.domain xs := by
  rw [← greedy_rank]
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have ht : Sound M q t := by
      rintro y s ⟨pre, eq⟩ h
      exact ok y s ⟨x :: pre, by simp [eq]⟩ h
    have hi := ih ht
    have hx := ok x t ⟨[],rfl⟩
    simp only [sizeOfMask, tally, rejected] at hi ⊢
    by_cases h : takeItem M q.domain x t
    · simp [h, h.1, hx h]; omega
    · by_cases a : q.domain x <;> by_cases b : q.keep x <;> simp [a,b,h] <;> omega

theorem count_union (P Q : Mask α) (xs : List α) :
    sizeOfMask (fun x => P x ∨ Q x) xs ≤ sizeOfMask P xs + sizeOfMask Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [sizeOfMask, tally] at ih ⊢
    by_cases a : P x <;> by_cases b : Q x <;> simp [a,b] <;> omega

def participation (qs : List (Test α)) (xs : List α) :=
  (qs.map fun q => sizeOfMask q.domain xs).sum

def decided (qs : List (Test α)) : Mask α := fun x => ∃ q ∈ qs, rejected q x

/-- Each test may use its own rank and weight order. Thus tests from the
primal and dual scans can be mixed in a single realised transcript.
Small domains are independent. All allowed domains have nullity at most b. -/
def Limited (xs : List α) (g b : Nat) (q : Test α) : Prop :=
  ∃ (M : Rank α) (ys : List α), xs.Perm ys ∧ Sound M q ys ∧
    (sizeOfMask q.domain ys < g → sizeOfMask q.domain ys = M.r (seen q.domain ys)) ∧
    sizeOfMask q.domain ys ≤ M.r (seen q.domain ys) + b

theorem mask_perm (P : Mask α) {xs ys : List α} (h : xs.Perm ys) :
    sizeOfMask P xs = sizeOfMask P ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sizeOfMask, tally] at *; omega
  | swap => simp only [sizeOfMask, tally]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem barrier (xs : List α) (qs : List (Test α)) (g b : Nat)
    (lim : ∀ q ∈ qs, Limited xs g b q) :
    g * sizeOfMask (decided qs) xs ≤ b * participation qs xs := by
  induction qs with
  | nil =>
    have h : decided ([] : List (Test α)) = fun _ => False := by funext; simp [decided]
    rw [h]
    suffices sizeOfMask (fun _ => False) xs = 0 by simp [this]
    clear lim
    induction xs <;> simp_all [sizeOfMask, tally]
  | cons q qs ih =>
    have tail := ih (fun p hp => lim p (List.mem_cons_of_mem _ hp))
    obtain ⟨M,ys,perm,ok,small,big⟩ := lim q (by simp)
    have one : g * sizeOfMask (rejected q) xs ≤ b * sizeOfMask q.domain xs := by
      rw [mask_perm _ perm, mask_perm _ perm]
      have hr := rejection_bound M q ys ok
      by_cases h : sizeOfMask q.domain ys < g
      · have := small h
        have hz : sizeOfMask (rejected q) ys = 0 := by omega
        simp [hz]
      · rw [Nat.mul_comm g]
        exact Nat.mul_le_mul (by omega) (by omega)
    have eq : decided (q :: qs) = fun x => rejected q x ∨ decided qs x := by
      funext x; simp [decided]
    rw [eq]
    refine Nat.le_trans (Nat.mul_le_mul_left g (count_union _ _ xs)) ?_
    change _ ≤ b * (sizeOfMask q.domain xs + participation qs xs)
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add one tail

end
end LinearMatroid

namespace LinearMatroid

/-- One productive test in a certified minor. The tested set has size a
and original rank ra. A disjoint contraction set has size c, rank rc,
and union rank u. The rejection bound uses the contracted rank u - rc.
The small-union assumption is the girth bound on the original polarity. -/
theorem productive_step {a c ra rc u d gain g b : Nat}
    (known : c ≤ d) (cost : rc ≤ c) (mono : ra ≤ u)
    (nullity : a ≤ ra + b) (short : a + c < g → u = a + c)
    (reject : gain + (u - rc) ≤ a) (positive : 0 < gain)
    (early : 2*d < g) :
    g / 2 ≤ a ∧ d + gain ≤ 2*d + b := by
  by_cases h : a + c < g
  · have := short h
    omega
  · omega

/-- Numerical certificate for an adaptive run. Before g/2 decisions each
productive step costs at least h participations and can add at most b+d
decisions when d are known. Beyond that threshold no bound is assumed.
Indices are participation remaining, initial decisions, final decisions. -/
inductive Progress (g h b : Nat) : Nat → Nat → Nat → Prop where
  | stop {fuel d} : Progress g h b fuel d d
  | step {fuel d next final} :
      (2*d < g → next ≤ 2*d + b) →
      Progress g h b fuel next final →
      Progress g h b (fuel+h) d final

/-- The smallness condition ensures the run cannot escape the regime
where the per-step estimate holds. Fuel may be rounded down to h per
productive step. -/
theorem progress_bound {g h b fuel d final : Nat}
    (run : Progress g h b fuel d final) (k : Nat)
    (budget : fuel < (k+1)*h)
    (small : 2 * (2^k * (d+b)) < g) :
    final + b ≤ 2^k * (d+b) := by
  induction run generalizing k with
  | stop =>
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
  | @step fuel d next final grow _ ih =>
    cases k with
    | zero => simp at budget; omega
    | succ k =>
      have hd : d+b ≤ 2^(k+1) * (d+b) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))
      have hn := grow (by omega)
      have le : 2^k * (next+b) ≤ 2^(k+1) * (d+b) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.succ_mul] at budget
      exact Nat.le_trans (ih k (by omega) (by omega)) le

end LinearMatroid
