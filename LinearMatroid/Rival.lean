import LinearMatroid.Cover

/-! Local comparison of parallelism scores, on the three-label restriction
after a common contraction. -/
namespace LinearMatroid.Rival
variable {V : Type}

def par (M : Rank V) (S : Mask V) (a b : V) : Nat :=
  M.r (add a S) + M.r (add b S) - (M.r S + M.r (add a (add b S)))

theorem swap (a b : V) (S : Mask V) : add a (add b S) = add b (add a S) := by
  funext x
  simp [add, or_left_comm]

theorem symm (M : Rank V) (S : Mask V) (a b : V) :
    par M S a b = par M S b a := by
  unfold par
  rw [swap a b]
  omega

theorem exactBit (M : Rank V) (S : Mask V) (a b : V) :
    par M S a b ≤ 1 ∧
    (par M S a b = 1 ↔ M.r S < M.r (add a S) ∧ M.r S < M.r (add b S) ∧
      M.r (add a (add b S)) = M.r (add a S)) := by
  have := M.step a S
  have := M.step b S
  have := M.step a (add b S)
  have h := M.step b (add a S)
  rw [swap b a] at h
  unfold par
  omega

theorem identity (M : Rank V) (S : Mask V) (a b : V) :
    par M S a b + M.r S + M.r (add a (add b S)) =
      M.r (add a S) + M.r (add b S) := by
  have := M.diminish a S (add b S) (fun _ h => .inr h)
  unfold par
  omega

theorem cancel (M : Rank V) (S : Mask V) (a b c : V) :
    par M (add c S) a b + par M S a c =
    par M (add b S) a c + par M S a b := by
  have := identity M S a b
  have := identity M S a c
  have := identity M (add c S) a b
  have h := identity M (add b S) a c
  rw [swap c b S] at h
  omega

/-- If a and c are parallel, then b is also in their class whenever
b is at least as useful as a alone and at most as useful as c beside a. -/
theorem between (M : Rank V) (S : Mask V) (a b c : V)
    (lo : M.r (add a S) ≤ M.r (add b S))
    (hi : M.r (add a (add b S)) ≤ M.r (add a (add c S))) :
    par M S a c ≤ par M S a b ∧ par M S a c ≤ par M S b c := by
  have := exactBit M S a c
  have := exactBit M S a b
  have := exactBit M S b c
  have := M.step b S
  have := M.step a (add b S)
  have d := M.diminish c (add a S) (add a (add b S)) (by
    rintro x (h|h)
    · exact .inl h
    · exact .inr (.inr h))
  have h := M.step a (add c (add b S))
  rw [swap c a S, swap c a (add b S), swap c b S] at d
  rw [swap c b S] at h
  have := M.step b (add c S)
  omega

/-- A clone of a scores at least as high as any third label. -/
theorem clone (M : Rank V) (S : Mask V) (a b c : V)
    (twin : par M S a c = par M S b c) :
    par M S a c ≤ par M S a b := by
  have := M.step a S
  have := M.step b S
  have := M.step c S
  have := exactBit M S a c
  have := exactBit M S b c
  have := exactBit M S a b
  have d := M.diminish a (add c S) (add b (add c S)) (fun _ h => .inr h)
  have h := M.step c (add a (add b S))
  rw [swap c a, swap c b] at h
  have := M.step a (add b S)
  omega

theorem weighted (M : Rank V) (S : Mask V) (a b c : V) (u v : Nat)
    (h : par M S a c ≤ par M S a b) :
    u * par M S a c + v * par M (add b S) a c ≤
    u * par M S a b + v * par M (add c S) a b := by
  have := cancel M S a b c
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (by omega))

end LinearMatroid.Rival
