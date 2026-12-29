import LinearMatroid.NoisyProbe

/-! A test reads true bits. Patch precisely the visited coordinates
of a proposed mask. A leaf score is immaterial to the path. -/
namespace LinearMatroid.ProbeCredit
open NoisyProbe
variable {α : Type} [DecidableEq α] {m : Nat} {S : α → Prop}

def path : {m : Nat} → {S : α → Prop} → NoisyProbe.Test α m S → Bits α → List α
  | _, _, .done .., _ => []
  | _, _, .ask i _ c, x => i :: path (c (x i)) x

omit [DecidableEq α] in
theorem available (t : NoisyProbe.Test α m S) (x : Bits α) :
    (path t x).Nodup ∧ ∀ i ∈ path t x, S i := by
  induction t with
  | done => simp [path]
  | ask i ok c ih =>
    obtain ⟨nd, valid⟩ := ih (x i)
    simp only [path, List.nodup_cons, List.mem_cons]
    exact ⟨⟨fun h => (valid i h).2 rfl, nd⟩, fun j h => h.elim
      (fun e => e.symm ▸ ok) (fun a => (valid j a).1)⟩

def patch (xs : List α) (x z : Bits α) : Bits α :=
  fun i => if i ∈ xs then x i else z i

omit [DecidableEq α] in
theorem replay (t : NoisyProbe.Test α m S) (x y : Bits α)
    (h : ∀ i ∈ path t x, x i = y i) :
    path t y = path t x ∧ run t y = run t x := by
  induction t with
  | done => simp [path, run]
  | ask i ok c ih =>
    simp only [path, List.mem_cons] at h
    have e := h i (.inl rfl)
    obtain ⟨a,b⟩ := ih (x i) (fun j hj => h j (.inr hj))
    simp only [path, run, ← e, a, b, and_self]

def errors (xs : List α) (x z : Bits α) :=
  (xs.filter fun i => x i != z i).length

theorem saved (xs ys : List α) (x z : Bits α) (nd : xs.Nodup) (sub : ys ⊆ xs)
    (ny : ys.Nodup) :
    errors xs x (patch ys x z) + errors ys x z = errors xs x z := by
  have split := List.filter_append_perm (fun i => decide (i ∈ ys)) xs
  have perm : (xs.filter fun i => decide (i ∈ ys)).Perm ys := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) ny).mpr
    intro i
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
  have left : (xs.filter fun i => x i != patch ys x z i) =
      ((xs.filter fun i => !decide (i ∈ ys)).filter fun i => x i != z i) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases h : i ∈ ys <;> simp [patch,h]
  unfold errors
  rw [left, ← (perm.filter (fun i => x i != z i)).length_eq, Nat.add_comm,
      ← List.length_append, ← List.filter_append]
  exact (split.filter _).length_eq

/-- Substitute a code for the patch and cancel its saved mismatch
charge against the log loss under the independent noise model. -/
theorem budget (K mu info bits mismatch alpha probes cost divergence : Rat)
    (record : mu * (info + K*mismatch - bits) ≤ cost)
    (law : divergence = info + alpha*probes + K*mismatch - bits) :
    mu * divergence ≤ cost + mu * alpha * probes := by
  rw [law]
  grind

/-- A second, cheaper code for locations gives a bound on errors
even along adaptively selected paths. -/
theorem adaptive (K mu info bits mismatch toll cost : Rat)
    (record : mu * (info + K*mismatch - bits) ≤ cost)
    (nonneg : 0 ≤ mu) (code : bits ≤ K/2*mismatch + toll) :
    mu * (info + K/2*mismatch) ≤ cost + mu*toll := by
  have := Rat.mul_nonneg nonneg (show 0 ≤ K/2*mismatch + toll - bits by grind)
  grind


/-- The penalty for passing to a genuine basis by resampling. -/
theorem resample (info price mismatch toll cost independent radius loss : Rat)
    (pos : 0 ≤ price) (bound : info + price*mismatch ≤ cost + toll)
    (coupling : radius ≤ mismatch + independent)
    (variational : loss ≤ info + price*radius) :
    loss ≤ cost + toll + price*independent := by
  have := Rat.mul_nonneg pos (show 0 ≤ mismatch + independent - radius by grind)
  grind

/-- A lower bound on soft survival forces mass in a finite edit ball. -/
theorem near (mass inside outside : Rat) (split : mass ≤ inside + outside)
    (far : 2*outside ≤ mass) : mass ≤ 2*inside := by
  grind

end LinearMatroid.ProbeCredit
