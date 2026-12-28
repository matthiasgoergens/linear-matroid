import LinearMatroid.SmoothRelease

/-! Only the gains over the shared pilot replicate a row budget
without a charge for the number of children. -/
namespace LinearMatroid.ActiveRelease
open Classical LocalOrder SharedSample CrossRelease Freeze GroupColours
noncomputable section
variable {α β : Type}

def gain (M : Rank α) (B S U : Mask α) (x : α) (t : List α) :=
  wins M B x t U ∧ ¬ wins M B x t S

theorem difference (M : Rank α) (B S U : Mask α) (sub : Sub S U) (xs : List α) :
    tally (gain M B S U) xs + tally (fun x t => wins M B x t S) xs =
      tally (fun x t => wins M B x t U) xs := by
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    rw [tally,tally,tally]
    by_cases s : wins M B x t S
    · have u := CrossRelease.mono M B x t sub s
      simp [gain,s,u] at *
      omega
    · simp [gain,s] at *
      omega

theorem count (M : Rank α) (B S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (basis : ∀ J, M.r (frozen B J) + sizeOfMask (fun y => B y ∧ J y) xs =
      M.r allItems) :
    tally (fun x t => wins M B x t S) xs = sizeOfMask (fun y => B y ∧ S y) xs := by
  have eq : pool (frozen B S) (active B S) xs = allItems := by
    funext y; simp [pool,seen,full,active,allItems,Classical.or_iff_not_imp_left]
  exact Nat.add_left_cancel ((total M (frozen B S) (active B S) xs).trans
    ((congrArg M.r eq).trans (basis S).symm))

/-- S includes both previous releases and the pilot at this node. -/
theorem charge (M : Rank α) (B S T : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (basis : ∀ J, M.r (frozen B J) + sizeOfMask (fun y => B y ∧ J y) xs =
      M.r allItems) :
    tally (gain M B S (join S T)) xs =
      sizeOfMask (fun y => B y ∧ T y ∧ ¬ S y) xs := by
  have e := difference M B S (join S T) (fun _ h => .inl h) xs
  rw [count M B S xs full basis,count M B (join S T) xs full basis] at e
  apply Nat.add_right_cancel (m := sizeOfMask (fun y => B y ∧ S y) xs)
  rw [e]
  clear e basis full
  unfold sizeOfMask
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    rw [tally,tally,tally]
    simp only [join] at *
    grind

/-- A grouped action list may overlap or repeat an earlier action. -/
theorem expandSub (G : β → Mask α) {X Y : Mask β} (sub : Sub X Y) :
    Sub (expand G X) (expand G Y) := by
  rintro y ⟨j,a,b⟩
  exact ⟨j,sub j a,b⟩

theorem groupCost (G : β → Mask α) (A : Mask β) (i : β) (xs : List α) :
    sizeOfMask (fun y => expand G (add i A) y ∧ ¬ expand G A y) xs ≤
      sizeOfMask (G i) xs := by
  have imp (y : α) (h : expand G (add i A) y ∧ ¬ expand G A y) : G i y := by
    obtain ⟨⟨j,e,g⟩,n⟩ := h
    rcases e with rfl | e
    · exact g
    exact False.elim (n ⟨j,e,g⟩)
  unfold sizeOfMask
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    rw [tally,tally]
    specialize imp x
    grind

/-- For a partition, charge every active nonpilot row exactly once. -/
theorem frontier (M : Rank α) (B S V : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs)
    (basis : ∀ J, M.r (frozen B J) + sizeOfMask (fun y => B y ∧ J y) xs =
      M.r allItems)
    (c : α → β) (cs : List β) (uniq : cs.Nodup) (all : ∀ x, c x ∈ cs) :
    (cs.map fun j => tally (gain M B S (join S (fun y => V y ∧ c y = j))) xs).sum =
      sizeOfMask (fun y => B y ∧ V y ∧ ¬ S y) xs := by
  simp only [charge M B S _ xs full basis]
  suffices aux : ∀ l : List β, l.Nodup →
      (l.map fun j => sizeOfMask (fun y => B y ∧ (V y ∧ c y = j) ∧ ¬ S y) xs).sum =
        sizeOfMask (fun y => B y ∧ V y ∧ ¬ S y ∧ c y ∈ l) xs by
    simpa [all] using aux cs uniq
  intro l
  induction l with
  | nil =>
    intro _
    clear basis full
    induction xs <;> simp_all [sizeOfMask,tally]
  | cons j l ih =>
    intro nd
    have h := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih h.2]
    clear basis full ih
    unfold sizeOfMask
    induction xs with
    | nil => simp [tally]
    | cons x t step =>
      rw [tally,tally,tally]
      simp only [List.mem_cons] at *
      grind

/-- A level can choose its next fanout separately for each parent.
The induction only needs aggregate bounds at the realised frontiers. -/
theorem growth (q : Nat → Nat) (d : Nat) (step : ∀ j, q (j+1) ≤ d * q j)
    (h : Nat) : q h ≤ d^h * q 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := Nat.mul_le_mul_left d ih
    rw [Nat.pow_succ,Nat.mul_comm (d^h),Nat.mul_assoc]
    exact Nat.le_trans (step h) e

end
end LinearMatroid.ActiveRelease
