import LinearMatroid.PrefixRows

/-! Selecting survivors after the two-row rejection test. -/
namespace LinearMatroid.ClassSelection
open HiddenFrame PrefixRows
open Freeze (join)
variable {α : Type}

def Three (C : Mask α) :=
  ∃ a b c, C a ∧ C b ∧ C c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Circuit test, singling out one member x. The remaining support
is minimal over P. -/
def Long (M : Rank α) (P B : Mask α) (k : Nat) :=
  ∀ (x : α) (T : Mask α), ¬ T x → Sub (add x T) B → Three (add x T) →
  Sp M (join P T) x → (∀ b, T b → ¬ Sp M (join P (dropRow T b)) x) →
  k ≤ M.r (join P (add x T))

variable {M : Rank α} {P B T H : Mask α} {x : α} {k : Nat}

/-- A missed incoming loser has a long circuit just before it arrives. -/
theorem incoming (mono : ∀ X Y : Mask α, Sub X Y → M.r X ≤ M.r Y)
    (big : Long M P B k) (before : Sub (join P T) H)
    (out : ¬ T x) (inside : Sub (add x T) B) (miss : Three (add x T))
    (dep : Sp M (join P T) x)
    (ess : ∀ b, T b → ¬ Sp M (join P (dropRow T b)) x) :
    k ≤ M.r H := by
  have h := big x T out inside miss dep ess
  rw [show join P (add x T) = add x (join P T) by funext z; simp [join,add,or_left_comm]] at h
  exact Nat.le_trans h (Nat.le_trans dep (mono _ _ before))

/-- A missed old loser creates a long circuit at its own contraction. -/
theorem old (mono : ∀ X Y : Mask α, Sub X Y → M.r X ≤ M.r Y)
    (big : Long M (add x P) B k) (before : Sub (join P T) H)
    (inside : Sub T B) (miss : Three T)
    (dep : Sp M (join P T) x)
    (ess : ∀ b, T b → ¬ Sp M (join P (dropRow T b)) x) :
    k ≤ M.r H := by
  obtain ⟨a,b,c,ha,_⟩ := (show Three T from miss)
  have circ := newCircuit M P T x ⟨a,ha⟩ dep ess mono
  let Q := add x P
  let U := dropRow T a
  have eq : add a U = T := by funext z; unfold add U dropRow; grind
  have fresh : ¬ U a := fun u => u.2 rfl
  have low (R : Mask α) := mono Q (join Q R) (fun _ e => Or.inl e)
  have d : Sp M (join Q U) a := by
    have h : PrefixRows.gain M Q T = PrefixRows.gain M Q U := circ.2.1 a ha
    have := low T
    have := low U
    unfold Sp
    rw [show add a (join Q U) = join Q T by
      rw [← eq]; funext z; simp [add,join,or_left_comm]]
    unfold PrefixRows.gain at h
    omega
  have e (y) (hy : U y) : ¬ Sp M (join Q (dropRow U y)) a := by
    have h : PrefixRows.gain M Q (dropRow U y) < PrefixRows.gain M Q U :=
      circ.2.2 a y ha hy.1 (Ne.symm hy.2)
    intro s
    have l : PrefixRows.gain M Q T = PrefixRows.gain M Q (dropRow T y) := circ.2.1 y hy.1
    have u : PrefixRows.gain M Q T = PrefixRows.gain M Q U := circ.2.1 a ha
    have iden : add a (join Q (dropRow U y)) = join Q (dropRow T y) := by
      have ne := hy.2
      funext z
      simp only [add,join,U,dropRow]
      grind only
    unfold PrefixRows.gain at l u
    unfold PrefixRows.gain at h
    unfold Sp at s
    rw [iden] at s
    omega
  have h := big a U fresh (eq.symm ▸ inside) (eq.symm ▸ miss) d e
  rw [eq, show join (add x P) T = add x (join P T) by funext z; simp [join,add,or_assoc]] at h
  exact Nat.le_trans h (Nat.le_trans dep (mono _ _ before))

/-- Selection after filtering. xs is the actual cheap prefix ending
at the last selected survivor. Removed elements are greedy losers. -/
theorem selected (M : Rank α) (xs : List α) (keep : Mask α) (k : Nat)
    (sound : ∀ x t, (∃ u, xs = u ++ x::t) → takeItem M allItems x t → keep x)
    (late : ∀ x t, (∃ u, xs = u ++ x::t) → keep x → ¬ takeItem M allItems x t →
      k ≤ M.r (seen allItems t)) :
    M.r (seen keep xs) = M.r (seen allItems xs) ∧
    min k (sizeOfMask keep xs) ≤ M.r (seen keep xs) := by
  have aux (ys : List α) (tail : ∃ u, xs = u ++ ys) :
      M.r (seen keep ys) = M.r (seen allItems ys) ∧
      min k (sizeOfMask keep ys) ≤ M.r (seen keep ys) := by
    induction ys with
    | nil =>
      rw [show seen keep [] = seen allItems [] by funext z; simp [seen]]
      simp [sizeOfMask,tally]
    | cons x t ih =>
      obtain ⟨u,g⟩ := tail
      obtain ⟨eq,le⟩ := ih ⟨u++[x], by simp [g]⟩
      have w : takeItem M allItems x t → keep x := sound x t ⟨u,g⟩
      have f := late x t ⟨u,g⟩
      have ew : takeItem M keep x t ↔ takeItem M allItems x t := by
        constructor
        · intro h
          have l := h.2
          have m := LocalOrder.total M (add x (seen keep t)) allItems t
          rw [show LocalOrder.pool (add x (seen keep t)) allItems t =
              add x (seen allItems t) by
            funext z; simp [LocalOrder.pool,seen,add,allItems]; grind] at m
          exact ⟨trivial,by omega⟩
        · exact fun h => restrict_take (fun _ _ => trivial) (w h) h
      rw [← greedy_rank, ← greedy_rank M allItems]
      simp only [sizeOfMask,tally,ew]
      unfold sizeOfMask at le
      rw [greedy_rank M keep t, greedy_rank M allItems t]
      split <;> split <;> first | omega | grind
  exact aux xs ⟨[],rfl⟩

end LinearMatroid.ClassSelection
