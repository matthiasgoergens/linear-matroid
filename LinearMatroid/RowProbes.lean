import LinearMatroid.RankPath

/-! Projected row probes with one representative per price chunk. -/
namespace LinearMatroid.RowProbes
open Freeze LocalOrder Classical
noncomputable section
variable {α : Type}

/-- A spanning certificate for the cheaper set in the projection
suffices to answer the membership test. -/
theorem spanTest (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {S T : Mask α} (sub : Sub S T) (eq : M.r S = M.r T) (x : α) :
    M.r S < M.r (add x S) ↔ M.r T < M.r (add x T) := by
  have h := RankPath.count M xs full (show Sub (add x S) (add x T) from
    fun y u => Or.imp_right (sub y) u)
  exact ⟨fun _ => by omega,Rank.smaller sub⟩

/-- At a split cut an outside contraction C has no influence on
any row in G, even if the other summands interact. -/
theorem splitTest (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P C G : Mask α) (x : α) (mem : G x)
    (split : M.r (join P C) + M.r (join P G) =
      M.r P + M.r (join (join P C) G)) :
    M.r P < M.r (add x P) ↔ M.r (join P C) < M.r (add x (join P C)) := by
  have h := dr M xs full
    (show Sub (add x P) (add x (join P C)) from
      fun _ u => Or.imp_right Or.inl u) G
  have e (S : Mask α) : join (add x S) G = join S G := by
    funext y; apply propext
    exact ⟨fun p => p.elim (fun q => q.elim (fun a => Or.inr (a.symm ▸ mem))
      Or.inl) Or.inr,fun p => Or.imp_left Or.inr p⟩
  rw [e,e] at h
  exact ⟨fun _ => by omega,Rank.smaller (fun _ a => Or.inl a)⟩

/-- In a uniform remaining block, if one row loses then all later
rows lose. Only the current cut needs uniformity. -/
theorem suffix (M : Rank α) {P Q : Mask α} (sub : Sub P Q) (x y : α)
    (same : M.r (add y P) = M.r (add x P))
    (loss : ¬ M.r P < M.r (add x P)) :
    ¬ M.r Q < M.r (add y Q) := by
  intro h
  have := Rank.smaller sub h
  omega

/-- With a single rank quota even for seen rows, at most one
row in the group can win. -/
theorem seenLoss (M : Rank α) (P : Mask α) (x y : α) (old : P x)
    (same : M.r (add y P) = M.r (add x P)) :
    ¬ M.r P < M.r (add y P) := by
  have e : add x P = P := by
    funext z
    exact propext ⟨fun u => u.elim (fun a => a.symm ▸ old) id,Or.inr⟩
  rw [same,e]
  omega

/-- When a nomination group breaks away, seen rows outside it
can be added to the complementary contraction for free. -/
theorem seenOutside (P C D : Mask α) (sub : Sub C D)
    (extra : ∀ x, D x → C x ∨ P x) : join P C = join P D := by
  funext x
  exact propext ⟨fun u => Or.imp_right (sub x) u,
    fun u => u.elim Or.inl (fun d => (extra x d).symm)⟩

/-- A chunk has a projected wins, b missed wins and c genuine
losses. The uniform-probe error numerator is a*c+(b+c)*(a+b). -/
theorem chunk (a b c : Nat) :
    a*c + (b+c)*(a+b) ≤ 2*(a+b)*c + b*(a+b+c) := by
  have := Nat.zero_le (2*b*c)
  grind

theorem pure (a b c e : Nat) (wrong : a+b ≤ e ∨ c ≤ e) :
    a*c + (b+c)*(a+b) ≤ (2*e+b)*(a+b+c) := by
  have := chunk a b c
  rcases wrong with h | h
  · have := Nat.mul_le_mul h (show c ≤ a+b+c by omega)
    grind
  · have := Nat.mul_le_mul (show a+b ≤ a+b+c by omega) h
    grind

theorem boundary (a b c : Nat) :
    2*(a*c + (b+c)*(a+b)) ≤ (a+b+c+2*b)*(a+b+c) := by
  have := chunk a b c
  rcases Nat.le_total (a+b) c with h | h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd] at *
    have := Nat.zero_le (d*d)
    grind
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have z := Nat.mul_self_le_mul_self h
    have t := congrArg (fun m => m*m) hd
    have := congrArg (fun m => m*c) hd
    grind

theorem rounding (size t len : Nat) (mixed : 2 ≤ len)
    (short : (len-1)*t < size) : len*t ≤ 2*size := by
  have := Nat.mul_le_mul_right t (show 1 ≤ len-1 by omega)
  rw [Nat.sub_mul] at short this
  omega

end
end LinearMatroid.RowProbes
