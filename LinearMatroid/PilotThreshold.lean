import LinearMatroid.Cover

/-! Locate one threshold from the jump list of the larger query. -/
namespace LinearMatroid.PilotThreshold
variable {α : Type}

/-- As more sampled winners are removed, the queried occurrence
can switch only from losing to winning. -/
theorem mono (M : Rank α) (x : α) (A : Nat → Mask α)
    (dec : ∀ i j, i ≤ j → Sub (A j) (A i))
    (i j : Nat) (le : i ≤ j) (h : M.r (A i) < M.r (add x (A i))) :
    M.r (A j) < M.r (add x (A j)) :=
  Rank.smaller (dec i j le) h

/-- If the table with x has not moved after normalising by the
remaining sample size, neither has the win bit. -/
theorem retained (M : Rank α) (x : α) (A B : Mask α)
    (n m : Nat) (small : M.r A + m ≤ M.r B + n)
    (same : M.r (add x A) + m = M.r (add x B) + n)
    (sub : Sub B A) :
    (M.r A < M.r (add x A)) ↔ (M.r B < M.r (add x B)) := by
  exact ⟨Rank.smaller sub, fun _ => by omega⟩

/-- With t removals (the sample keys dearer than x), the
answer is one comparison with the first successful jump.
Index zero and no successful jump give constant answers. -/
theorem threshold (win : Nat → Prop) (jump : Nat → Prop)
    (up : ∀ i j, i ≤ j → win i → win j)
    (detect : ∀ i, ¬ win i → win (i+1) → jump (i+1))
    (n : Nat) : (∀ i, i ≤ n → ¬ win i) ∨
      ∃ t, t ≤ n ∧ (t = 0 ∨ jump t) ∧ ∀ i, win i ↔ t ≤ i := by
  induction n with
  | zero =>
    by_cases h : win 0
    · exact .inr ⟨0,by omega,.inl rfl,fun i =>
        ⟨fun _ => Nat.zero_le _,fun a => up 0 i a h⟩⟩
    · exact .inl fun i l => by rwa [show i = 0 by omega]
  | succ n ih =>
    rcases ih with a|⟨t,b,c,d⟩
    · by_cases h : win (n+1)
      · refine .inr ⟨n+1,by omega,.inr (detect n (a n (by omega)) h),?_⟩
        intro i
        exact ⟨fun w => Nat.lt_of_not_ge (fun l => a i l w),fun u => up _ _ u h⟩
      · refine .inl fun i l => ?_
        by_cases b : i = n+1
        · rwa [b]
        exact a i (by omega)
    · exact .inr ⟨t,by omega,c,d⟩

/-- A wrong majority costs at least half a block of copies. -/
theorem mistake (q c : Nat) (truth : Bool)
    (wrong : decide (q ≤ 2*c) ≠ truth) :
    q ≤ 2 * (if truth then q-c else c) := by
  cases truth <;> simp at * <;> omega

/-- The chosen sample density buys quadratic error in the
repair sampling rate 1/d. -/
theorem rate (v b h q d err : Nat)
    (variance : err * err ≤ 4 * (q-1) * h * (b*b*v))
    (cap : 4 * (q-1) * h * (b*b) * (d*d*d*d) ≤ v) :
    d*d*err ≤ v := by
  have a := Nat.mul_le_mul_right (d*d*d*d) variance
  have c := Nat.mul_le_mul_right v cap
  have e : d*d*err * (d*d*err) ≤ v*v := by
    apply Nat.le_trans _ c
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a
  apply Nat.le_of_not_gt
  intro f
  exact Nat.not_lt_of_ge e (Nat.mul_lt_mul_of_lt_of_lt f f)
end LinearMatroid.PilotThreshold
