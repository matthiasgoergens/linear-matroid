import LinearMatroid.BatchSpan

/-! Common closure can be charged at an arbitrary promoted set W.
The scan need not explicitly insert the spanned labels. -/
namespace LinearMatroid.ParallelSpan
open Classical Freeze HiddenHierarchy LocalOrder MarkSpan BatchSpan
noncomputable section
variable {α β γ : Type} {A B R : Rank α} {W K Y : Mask α}
variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

theorem virtualRank (M : Rank α) (h : M.r (join W K) = M.r W)
    (V : Mask α) :
    M.r (join (join W K) V) = M.r (join W V) := by
  have := dr M xs full (show Sub W (join W K) from fun _ => Or.inl) V
  have := mono M xs full (show Sub (join W V) (join (join W K) V) from
    fun _ u => Or.imp Or.inl id u)
  omega

theorem virtualPick (M : Rank α) (h : M.r (join W K) = M.r W)
    (x : α) (l : List α) :
    pick M (join W K) allItems x l ↔ pick M W allItems x l := by
  have e (U : Mask α) : add x (pool U allItems l) =
      join U (add x (seen allItems l)) := by
    funext y; simp [add,pool,join,or_left_comm]
  unfold pick
  rw [e,e,virtualRank xs full M h]
  exact and_congr_right fun _ => by
    change M.r (join (join W K) (seen allItems l)) < _ ↔ _
    rw [virtualRank xs full M h]
    rfl

theorem deficit (dom : Dominates R A)
    (sub : Sub W Y) (same : A.r Y = R.r Y)
    (span : A.r (join W K) = A.r W)
    (l : List α) :
    tally (pick R (join W K) allItems) l + R.r (join Y K) ≤
    tally (pick A W allItems) l + R.r allItems := by
  have eq : pick A (join W K) allItems = pick A W allItems := by
    funext x t; exact propext (virtualPick xs full A span x t)
  have a := total A (join W K) allItems l
  rw [eq] at a
  have := total R (join W K) allItems l
  have := dom (pool (join W K) allItems l) allItems (fun _ _ => trivial)
  have := mono A xs full (show Sub Y allItems from fun _ _ => trivial)
  have := dr R xs full sub K
  have := mono R xs full (show Sub W (join W K) from fun _ => Or.inl)
  have z := dom (fun _ => False) W (fun _ h => h.elim)
  rw [R.zero,A.zero] at z
  omega

theorem cost (da : Dominates R A) (db : Dominates R B)
    (sub : Sub W Y) (ra : A.r Y = R.r Y) (rb : B.r Y = R.r Y)
    (sa : A.r (join W K) = A.r W) (sb : B.r (join W K) = B.r W)
    (l : List α) :
    errors A B W l ≤ 2 * (R.r allItems - R.r (join Y K)) := by
  have a := deficit xs full da sub ra sa l
  have b := deficit xs full db sub rb sb l
  have c := BatchSpan.count da db (join W K) l
  have ea : pick A (join W K) allItems = pick A W allItems := by
    funext x t; exact propext (virtualPick xs full A sa x t)
  have eb : pick B (join W K) allItems = pick B W allItems := by
    funext x t; exact propext (virtualPick xs full B sb x t)
  unfold errors at *
  rw [ea,eb] at c
  omega

theorem batch (da : Dominates R A) (db : Dominates R B)
    (sub : Sub W Y) (ra : A.r Y = R.r Y) (rb : B.r Y = R.r Y)
    (sa : A.r (join W K) = A.r W) (sb : B.r (join W K) = B.r W)
    (test : BatchCells.Test α β γ) (cs : List β) (bs : List α)
    (coins : ∀ b ∈ bs, test.row b ∈ cs)
    (good : ∀ b ∈ bs, BatchCells.Good test b)
    (run : ∀ C, ∃ l, BatchCells.bill test bs C ≤ errors A B W l) :
    bs.length ≤ 4 * (R.r allItems - R.r (join Y K)) := by
  rw [show 4 = 2*2 from rfl, Nat.mul_assoc]
  apply BatchCells.bound test cs bs coins good
  intro C
  obtain ⟨l,le⟩ := run C
  exact Nat.le_trans le (cost xs full da db sub ra rb sa sb l)

omit xs full in
/-- Each basis member pays once per batch until it is spanned.
The residual ranks may be smaller than this charge. -/
theorem schedule (times : List Nat) (loss : Nat → Nat) (rounds : Nat)
    (le : ∀ i, i < rounds → loss i ≤ 4 * (times.map
      (fun t => if i < t then 1 else 0)).sum) :
    ((List.range rounds).map loss).sum ≤ 4 * times.sum := by
  have ident (j : Nat) (ts : List Nat) :
      (((List.range j).map (fun i => (ts.map
        (fun t => if i < t then 1 else 0)).sum))).sum =
      (ts.map (min j)).sum := by
    induction j with
    | zero =>
      simp only [List.range_zero,List.map_nil,List.sum_nil]
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [← ih]
    | succ j ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      clear ih
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.map_cons,List.sum_cons]
        split <;> omega
  have aux (l : List Nat) (h : ∀ i ∈ l, i < rounds) :
      (l.map loss).sum ≤ 4 * (l.map (fun i => (times.map
        (fun t => if i < t then 1 else 0)).sum)).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have := le i (h i (by simp))
      have := ih (fun k hk => h k (by simp [hk]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have u := aux (List.range rounds) (fun _ => List.mem_range.mp)
  rw [ident] at u
  refine Nat.le_trans u ?_
  apply Nat.mul_le_mul_left
  clear u aux le
  induction times with
  | nil => exact Nat.le_refl _
  | cons t ts ih => exact Nat.add_le_add (Nat.min_le_right _ _) ih
end
end LinearMatroid.ParallelSpan
