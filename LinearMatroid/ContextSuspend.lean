import LinearMatroid.Noisy

/-! Context-dependent suspensions. D x is any known subset of the
strict predecessors of x. Only the common seeds pay for lost winners. -/
namespace LinearMatroid.ContextSuspend
open Classical LocalOrder Freeze Noisy
noncomputable section
variable {α : Type}

def skip (M : Rank α) (D : α → Mask α) (H : Mask α) : Mask α :=
  fun x => M.r (add x (join H (D x))) ≤ M.r (join H (D x))

theorem grows (M : Rank α) (D : α → Mask α) {H K : Mask α} (h : Sub H K) :
    Sub (skip M D H) (skip M D K) := by
  intro x hx
  apply Nat.le_of_not_gt
  intro w
  exact Nat.not_lt_of_ge hx (Rank.smaller (A := join H (D x))
    (fun y m => Or.imp (h y) id m) w)

theorem seed (M : Rank α) (D : α → Mask α) (H : Mask α) :
    Sub H (skip M D H) := by
  intro x hx
  unfold skip
  rw [show add x (join H (D x)) = join H (D x) by
    funext y; simp only [add,join]; grind]
  exact Nat.le_refl _

theorem lost (M : Rank α) (D : α → Mask α) (H : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (known : ∀ x t, (∃ a, xs = a ++ x::t) → ∀ y, D x y → y ∈ t) :
    tally (fun x t => skip M D H x ∧ takeItem M allItems x t) xs ≤ M.r H := by
  have bound (l : List α) (suf : ∃ a, xs = a ++ l) :
      tally (fun x t => skip M D H x ∧ takeItem M allItems x t) l +
      tally (pick M H allItems) l ≤ tally (takeItem M allItems) l := by
    induction l with
    | nil => simp [tally]
    | cons x t ih =>
      obtain ⟨a,eq⟩ := suf
      specialize ih ⟨a ++ [x], by simp [eq]⟩
      have good (u : pick M H allItems x t) :
          takeItem M allItems x t ∧ ¬ skip M D H x := by
        refine ⟨⟨trivial, Rank.smaller (fun _ e => Or.inr e) u.2⟩, ?_⟩
        intro e
        exact Nat.not_lt_of_ge e (Rank.smaller (A := join H (D x))
          (fun y m => m.imp_right (fun d => ⟨known x t ⟨a,eq⟩ y d,trivial⟩)) u.2)
      simp only [tally]
      grind
  have b := bound xs ⟨[], rfl⟩
  have c := total M H allItems xs
  rw [show pool H allItems xs = allItems by funext x; simp [pool,seen,full,allItems]] at c
  rw [greedy_rank, show seen allItems xs = allItems by funext x; simp [seen,full]] at b
  omega

/-- A prediction that wins after deleting S misses at most the
original winners in S. S need not have small rank. -/
theorem restore (M : Rank α) (S W : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → W x → takeItem M (fun y => ¬ S y) x t) :
    mistakes W (takeItem M allItems) xs ≤
      tally (fun x t => S x ∧ takeItem M allItems x t) xs := by
  let A := fun y => ¬ S y
  have count (l : List α) (suf : ∃ a, xs = a ++ l) :
      mistakes W (takeItem M allItems) l + tally (takeItem M allItems) l ≤
      tally (fun x t => S x ∧ takeItem M allItems x t) l + tally (takeItem M A) l := by
    induction l with
    | nil => simp [mistakes,tally]
    | cons x t ih =>
      obtain ⟨a,eq⟩ := suf
      specialize ih ⟨a ++ [x], by simp [eq]⟩
      have u : W x → takeItem M A x t := wins x t ⟨a,eq⟩
      have v (e : ¬ S x) (w : takeItem M allItems x t) : takeItem M A x t :=
        restrict_take (fun _ _ => trivial) e w
      simp only [mistakes,tally] at ih ⊢
      grind
  have h := count xs ⟨[],rfl⟩
  have b := Nomination.pool_bound M (fun _ => False) A xs full
  have eq : pick M (fun _ => False) A = takeItem M A := by
    funext x t
    rw [pick, takeItem, show pool (fun _ => False) A t = seen A t by
      funext y; simp [pool]]
  rw [eq] at b
  rw [greedy_rank, show seen allItems xs = allItems by funext x; simp [seen,full]] at h
  omega

/-- One contraction budget simultaneously bounds the two kinds of errors. -/
theorem both (M : Rank α) (D : α → Mask α) (H W : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (known : ∀ x t, (∃ a, xs = a ++ x::t) → ∀ y, D x y → y ∈ t)
    (wins : ∀ x t, (∃ a, xs = a ++ x::t) → W x →
      takeItem M (fun y => ¬ skip M D H y) x t) :
    mistakes W (takeItem M allItems) xs ≤ M.r H ∧
    tally (fun x t => skip M D H x ∧ takeItem M allItems x t) xs ≤ M.r H :=
  let h := lost M D H xs full known
  ⟨Nat.le_trans (restore M _ W xs full wins) h, h⟩

/-- If x survives, each successive nomination in its row has to
escape both the earlier nominations and its own known context. -/
theorem escapes (M : Rank α) (D : α → Mask α) (history H : Mask α)
    (sub : Sub history H) (x : α) (live : ¬ skip M D H x) :
    M.r (join history (D x)) < M.r (add x (join history (D x))) :=
  Nat.lt_of_not_ge (fun h => live (grows M D sub x h))

/-- Either polarity is allowed. At the last round all covered targets
are suspended. A high rank of the suspension itself is immaterial. -/
theorem progress (h w : Nat → Nat) (d z g : Nat) (start : h 0 = 0)
    (step : ∀ i, i < d → h (i+1) ≤ h i + w i)
    (nom : ∀ i, i < d → w i ≤ 96*h i + z)
    (loss : g ≤ 96*h d + z) : g ≤ 97^d * z := by
  have := Noisy.score h d z start (by
    intro i e
    have := step i e
    have := nom i e
    omega)
  omega

/-- Maximising |S| - 97 price(S) bounds *every* residual set,
including ones depending on the future comparison outcomes. -/
theorem residual (s union extra b price joint : Nat)
    (opt : union + 97*b ≤ s + 97*joint)
    (disjoint : union = s + extra)
    (subadd : joint ≤ b + price) : extra ≤ 97*price := by omega

/-- The initial suspension and the best nominee wave give a common
score z. The starting price b can itself be paid out of that score. -/
theorem priced (h w : Nat → Nat) (s b d z g : Nat)
    (opt : 97*b ≤ s) (loss : s ≤ 96*b + z) (start : h 0 = b)
    (step : ∀ i, i < d → h (i+1) ≤ h i + w i)
    (nom : ∀ i, i < d → w i ≤ 96*h i + z)
    (covered : g + b ≤ s + h d) :
    g ≤ 97*z + 2*(97^d*z) := by
  have bound (i : Nat) (le : i ≤ d) :
      96*h i + z ≤ 97^i*(97*z) := by
    induction i with
    | zero => simp only [start, Nat.pow_zero, Nat.one_mul]; omega
    | succ i ih =>
      have := step i le
      have := nom i le
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (97^i),Nat.mul_assoc]
      omega
  have a := bound d (Nat.le_refl _)
  rw [← Nat.mul_assoc,Nat.mul_comm (97^d),Nat.mul_assoc] at a
  omega

end
end LinearMatroid.ContextSuspend
