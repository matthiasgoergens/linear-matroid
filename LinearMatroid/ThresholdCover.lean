import LinearMatroid.TransversalNomination
import LinearMatroid.Redirect

/-! Sampling threshold rows with a private fallback at each threshold. -/
namespace LinearMatroid.ThresholdCover
open Classical FreeRows Repair TransversalNomination LocalOrder SwapComponents
noncomputable section
variable {α : Type}

/-- Count a property of the canonical assignment at row i. This
includes properties depending on which key was assigned. -/
def reports (event : Mask α → α → Prop) (S : Mask α) (xs : List α) :=
  count (fun i => event (add i S) i) xs

def sampled (event : Mask α → α → Prop) (S : Mask α) (xs : List α) :=
  count (fun i => S i ∧ event S i) xs

theorem load (c : Nat) (xs : List α) (nd : xs.Nodup) (event : Mask α → α → Prop) :
    massD c xs (fun S => reports event S xs) =
      (c+1) * massD c xs (fun S => sampled event S xs) :=
  insertMass c xs nd event xs (fun _ h => h)

theorem bound (c : Nat) (xs : List α) (nd : xs.Nodup) (bad : Mask α → α → Prop)
    (k : Nat) (matching : ∀ S, sampled bad S xs ≤ k) :
    massD c xs (fun S => reports bad S xs) ≤ (c+1) * massD c xs (fun _ => k) := by
  rw [load c xs nd bad]
  exact Nat.mul_le_mul_left _ (mono _ _ _ _ matching)

theorem many (c : Nat) (xs : List α) (nd : xs.Nodup) (hit : Mask α → α → Prop)
    (nu : Nat) (cover : ∀ S, nu ≤ reports hit S xs + sampled hit S xs) :
    (c+1) * massD c xs (fun _ => nu) ≤
      (c+2) * massD c xs (fun S => reports hit S xs) := by
  have h := mono c xs _ _ cover
  rw [plus] at h
  have t := Nat.mul_le_mul_left (c+1) h
  rw [Nat.mul_add,← load c xs nd hit] at t
  rw [Nat.succ_mul (c+1)]
  exact t

/-- A basis consists of the old labels A and one extra label d.
If x can replace d, then in the optimum d precedes x. Here P is
the prefix before x. Its greedy winners are part of A whenever
d has not appeared. -/
theorem fallback (M : Rank α) (A P : Mask α) (x d : α)
    (matched : M.r A < M.r (add x A))
    (prefixRank : M.r (fun y => A y ∧ P y) = M.r P ∨ P d)
    (skipped : M.r (add x P) = M.r P)
    (mon : ∀ U V, Sub U V → M.r U ≤ M.r V) : P d := by
  rcases prefixRank with h | h
  · have rise := Rank.smaller (A:=fun y => A y ∧ P y) (fun _ u => u.1) matched
    have bound := mon _ (add x P) (show Sub (add x (fun y => A y ∧ P y)) (add x P)
      from fun _ u => u.imp_right And.right)
    omega
  · exact h

/-- Releasing a contraction cannot remove any previously selected key. -/
theorem release (M : Rank α) (C D A B : Mask α) (x : α) (t : List α)
    (less : Sub D C) (extra : ∀ y, B y → A y ∨ C y) (keep : Sub A B)
    (old : pick M C A x t) : pick M D B x t := by
  refine ⟨keep x old.1,Rank.smaller ?_ old.2⟩
  rintro y (h|⟨m,h⟩)
  · exact .inl (less y h)
  · exact (extra y h).elim (fun a => .inr ⟨m,a⟩) Or.inl

/-- Guessed predecessors can be incorrect. Once their bad comparisons
are covered by H, a true test with both endpoints outside H certifies
a rejection after contracting H. -/
theorem redirect (M : Rank α) (p : α → α → Prop) (H : Mask α)
    (x y : α) (t : List α) (hx : ¬H x) (hy : ¬H y) (cheap : y ∈ t)
    (safe : ∀ u v, p u v → ¬H u → ¬H v → (v = x ∨ v ∈ t) → u ∈ t)
    (rule : ¬SwapLink.wins M x (Redirect.cover p x (fun u => u = y))) :
    ¬pick M H (fun v => ¬H v) x t := by
  intro w
  refine rule (Rank.smaller ?_ w.2)
  intro z h
  by_cases b : H z
  · exact .inl b
  refine .inr ⟨?_,b⟩
  rcases h with e | ⟨u,rfl,e|e⟩
  · exact safe z x e b hx (.inl rfl)
  · exact e.symm ▸ cheap
  · exact safe z _ e b hy (.inr cheap)

/-- The contracted optimum is contained in the original optimum
and loses exactly r(H) labels, including all winners in H. -/
theorem lost (M : Rank α) (H : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (fun x t => takeItem M allItems x t ∧ ¬pick M H (fun v => ¬H v) x t) xs =
      M.r H := by
  let Q := pick M H (fun v => ¬H v)
  have inc (x : α) (t : List α) (h : Q x t) : takeItem M allItems x t := by
    refine ⟨trivial,Rank.smaller ?_ h.2⟩
    intro y u
    by_cases a : H y
    · exact .inl a
    · exact .inr ⟨u.1,a⟩
  have eq (ys : List α) :
      tally (fun x t => takeItem M allItems x t ∧ ¬Q x t) ys + tally Q ys =
      tally (takeItem M allItems) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have := inc x t
      simp only [tally]
      grind
  have e := eq xs
  unfold Q at e
  rw [greedy_rank,show seen allItems xs = allItems by funext x; simp [seen,full]] at e
  have a := total M H (fun v => ¬H v) xs
  rw [show pool H (fun v => ¬H v) xs = allItems by
    funext x; simp [pool,seen,full,allItems,Classical.em]] at a
  omega

end
end LinearMatroid.ThresholdCover
