import LinearMatroid.LocalOrder

/-! Restore exceptions to a projected collection of distinct nominations.
The contraction C is provisional, with no assumptions on its weights. -/
namespace LinearMatroid.Nomination
open Classical LocalOrder
noncomputable section
variable {α : Type}

def outside (C : Mask α) : Mask α := fun x => ¬ C x
def allowed (C H : Mask α) : Mask α := fun x => ¬ C x ∧ ¬ H x
def core (W H : Mask α) : Mask α := fun x => W x ∨ H x

/-- A nominated winner has a hyperplane containing the provisional
contraction and all cheaper competitors except the suspended labels. -/
def witness (M : Rank α) (C H : Mask α) (x : α) (t : List α) :=
  allowed C H x ∧ ∃ F : Mask α, Sub C F ∧ Sub (seen (allowed C H) t) F ∧
    M.r F < M.r (add x F)

theorem projected (M : Rank α) (C H : Mask α) (x : α) (t : List α)
    (h : witness M C H x t) : pick M C (allowed C H) x t := by
  obtain ⟨ok,F,a,b,c⟩ := h
  exact ⟨ok, Rank.smaller (fun y e => e.elim (a y) (b y)) c⟩

theorem pool_full (C : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    pool C (outside C) xs = allItems := by
  funext x
  simp [pool,seen,full,outside,allItems]
  exact Classical.em _

theorem pool_bound (M : Rank α) (C A : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    M.r C + tally (pick M C A) xs ≤ M.r allItems := by
  rw [total]
  have q := total M (pool C A xs) allItems xs
  rw [show pool (pool C A xs) allItems xs = allItems by
    funext x; simp [pool,seen,allItems,full]] at q
  omega

/-- If W fills the projected rank, solving only W plus exceptions
gives the entire projected optimum, whose winners lift globally. -/
theorem restore (M : Rank α) (C H W : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (disj : Sub (core W H) (outside C))
    (fills : M.r C + sizeOfMask W xs = M.r allItems)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → W x → witness M C H x t)
    (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) :
    (pick M C (outside C) x t ↔ pick M C (core W H) x t) ∧
    (pick M C (core W H) x t → takeItem M allItems x t) := by
  have eq : ∀ y u, (∃ a, xs = a ++ y::u) →
      (W y ↔ pick M C (allowed C H) y u) :=
    exact_at (P := fun y _ => W y)
      (fun y u p h => projected M C H y u (wins y u p h)) (by
        have := pool_bound M C (allowed C H) xs full
        unfold sizeOfMask at fills
        omega)
  have sub (y : α) (u : List α) (p : ∃ a, xs = a ++ y::u)
      (h : pick M C (outside C) y u) : pick M C (core W H) y u := by
    refine ⟨?_,Rank.smaller (fun z e => e.imp_right (fun f => ⟨f.1,disj z f.2⟩)) h.2⟩
    by_cases b : H y
    · exact .inr b
    exact .inl ((eq y u p).mpr ⟨⟨h.1,b⟩,
      Rank.smaller (fun _ e => e.imp_right (fun f => ⟨f.1,f.2.1⟩)) h.2⟩)
  have same := exact_at sub (by
    have a := total M C (outside C) xs
    rw [pool_full C xs full] at a
    have := pool_bound M C (core W H) xs full
    omega) x t pos
  refine ⟨same,fun h => ⟨trivial,Rank.smaller ?_ (same.mpr h).2⟩⟩
  intro y hy
  by_cases b : C y
  · exact .inl b
  exact .inr ⟨hy.1,b⟩

/-- Expected sizes after clearing denominators. We charge a recursive
half-sample in the dual of the core, then the residual original problem. -/
theorem savings (n w h s v residual : Nat)
    (small : 4*h ≤ w) (sample : 2*s ≤ w+h) (filter : v ≤ 2*h)
    (lift : residual + (w+h) ≤ n+v) :
    8*(s+residual) + w ≤ 8*n := by omega

end
end LinearMatroid.Nomination

namespace LinearMatroid.Nomination
/-- Choose the round maximising w - 3h. Suspended labels accumulate
only from earlier nominations. -/
theorem amplify (h w : Nat → Nat) (d budget : Nat) (start : h 0 = 0)
    (step : ∀ j, j < d → h (j+1) ≤ h j + w j)
    (score : ∀ j, j ≤ d → w j ≤ 3*h j + budget) :
    w d ≤ 4^d * budget := by
  have bound (i : Nat) (le : i ≤ d) : 3*h i + budget ≤ 4^i * budget := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (4^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans (score d (by omega)) (bound d (by omega))

theorem net (n w h s v residual gain : Nat)
    (score : gain + 3*h ≤ w) (sample : 2*s ≤ w+h) (filter : v ≤ 2*h)
    (lift : residual + (w+h) ≤ n+v) :
    2*(s+residual) + gain ≤ 2*n := by omega

/-- d earlier rounds excluding fresh improving outsiders exhaust every
row with at most d such outsiders. -/
theorem exhausted {α : Type} (bad : List α) (past : List α)
    (nd : past.Nodup) (len : bad.length ≤ past.length)
    (sub : ∀ x ∈ past, x ∈ bad) (x : α) (fresh : x ∉ past) : x ∉ bad := by
  intro hx
  have a : (x::past).Nodup := List.nodup_cons.mpr ⟨fresh,nd⟩
  have b : x::past ⊆ bad := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|e
    · exact hx
    exact sub y e
  have := a.length_le_of_subset b
  simp only [List.length_cons] at this
  omega
end LinearMatroid.Nomination

namespace LinearMatroid.Nomination
/-- In a rank-three quotient of the Vamos matroid every union of
three legs has rank three. The deficit propagates from each leg to
supersets. These facts and submodularity rule out three simultaneous
proper images AC, BC, AD. -/
theorem obstruction (a b c d ab ac ad bc bd cd : Nat)
    (hac : ac ≤ 2) (hbc : bc ≤ 2) (had : ad ≤ 2)
    (meetA : a+3 ≤ ac+ad) (meetC : c+3 ≤ ac+bc)
    (upAB : ab ≤ a+1) (meetB : b+3 ≤ ab+bc)
    (upBD : bd ≤ b+1) (meetD : d+3 ≤ bd+ad)
    (disjoint : cd ≤ c+d) (spans : 3 ≤ cd) : False := by omega
end LinearMatroid.Nomination

namespace LinearMatroid.Nomination
/-- If each outsider raises rank over the earlier global suspensions,
it raises rank over its own row history. Lists put newest first. -/
theorem flatGrowth {α : Type} (M : Rank α) (xs : List α)
    (fresh : ∀ x t, (∃ a, xs = a ++ x::t) →
      ∃ H, Sub (seen allItems t) H ∧ M.r H < M.r (add x H)) :
    xs.length ≤ M.r (seen allItems xs) := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    obtain ⟨H,sub,h⟩ := fresh x t ⟨[],rfl⟩
    have u := Rank.smaller sub h
    specialize ih (by
      rintro y ys ⟨a,rfl⟩
      exact fresh y ys ⟨x::a,rfl⟩)
    have eq : seen allItems (x::t) = add x (seen allItems t) := by
      funext z; simp [seen,allItems,add]
    rw [eq,List.length_cons]
    omega

/-- An unsuccessful round passes enough slack for the next pilot.
Here k is the NEXT denominator and the present one is 128*k*k. -/
theorem flatStep (n h w next k : Nat) (pos : 1 ≤ k)
    (small : 128*k*k*h ≤ n) (fail : 128*k*k*w ≤ n)
    (growth : next ≤ h+w) :
    64*k*k*next ≤ n ∧ k*next ≤ n := by
  have u := Nat.mul_le_mul_left (64*k*k) growth
  rw [Nat.mul_add] at u
  have eq : 128*k*k = 2*(64*k*k) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
  rw [eq,Nat.mul_assoc 2] at small fail
  have a : 64*k*k*next ≤ n := by omega
  refine ⟨a, Nat.le_trans (Nat.mul_le_mul_right next ?_) a⟩
  exact Nat.le_mul_of_pos_left k (by omega)

/-- Common denominator units for expected sizes. Pilot and filtered
suspensions cost at most w/8 each. -/
theorem flatNet (n w pilot h s v residual : Nat)
    (hp : 8*pilot ≤ w) (hh : 8*h ≤ w)
    (sample : 2*s ≤ w+h) (filter : v ≤ 2*h)
    (lift : residual + (w+h) ≤ n+v) :
    16*(pilot+s+residual) + 3*w ≤ 16*n := by omega
end LinearMatroid.Nomination
