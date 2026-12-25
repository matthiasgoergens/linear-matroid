import LinearMatroid.LaminarScreen

/-! A schedule optimal under exchanges has a tight set of jobs.
Slots are matroids on jobs. Release dates enter only in the last step. -/
namespace LinearMatroid.QuotaSchedule
open LaminarScreen
variable {α σ : Type}

def Sp (M : Rank α) (P : Mask α) (x : α) := M.r (add x P) = M.r P

theorem extendSpan {M : Rank α} {P Q : Mask α} {x : α}
    (sub : Sub P Q) (h : Sp M P x) : Sp M Q x := by
  have := M.diminish x P Q sub
  have := M.step x Q
  unfold Sp at *
  omega

def erase (T : Mask α) (y : α) : Mask α := fun z => T z ∧ z ≠ y

/-- A free job is spanned even after dropping every non-replaceable
slot occupant. Here outside U, the occupant still raises rank after
inserting x, since otherwise it could be replaced. -/
theorem freeSpanned (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {T U : Mask α} {x : α} (maximal : Sp M T x)
    (fixedJobs : ∀ y, T y → ¬U y →
      M.r (add x (erase T y)) < M.r (add y (add x (erase T y)))) :
    Sp M (fun z => T z ∧ U z) x := by
  let keep (ys : List α) : Mask α := fun z => T z ∧ (z ∈ ys → U z)
  have h (ys : List α) : Sp M (keep ys) x := by
    induction ys with
    | nil => simpa [keep] using maximal
    | cons y ys ih =>
      by_cases b : T y ∧ ¬U y ∧ y ∉ ys
      · have up := Rank.smaller (A := add x (keep (y::ys)))
          (fun z hz => Or.imp id (fun a => ⟨a.1, by
            intro e; subst z; exact b.2.1 (a.2 (by simp))⟩) hz)
          (fixedJobs y b.1 b.2.1)
        have restore : add y (keep (y::ys)) = keep ys := by
          funext z; simp only [keep,add,List.mem_cons]; grind
        rw [show add y (add x (keep (y::ys))) = add x (keep ys) by
          rw [← restore]; funext z; simp [add, or_left_comm]] at up
        have a := M.step y (keep (y::ys))
        rw [restore] at a
        have := M.step x (keep (y::ys))
        unfold Sp at *
        omega
      · rw [show keep (y::ys) = keep ys by
          funext z; simp only [keep,List.mem_cons]; grind]
        exact ih
  simpa [keep,full] using h xs

/-- If a swap inserts a spanned job and preserves rank, it can
only shrink the span, and in fact preserves it. -/
theorem back (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {P Q : Mask α} {x y : α} (sub : Sub Q (add x P))
    (enter : Sp M P x) (same : M.r Q = M.r P) (h : Sp M Q y) :
    Sp M P y := by
  have e := extendSpan sub h
  have := rankMono M xs full (U := add y P) (V := add y (add x P))
    (fun z hz => Or.imp id Or.inr hz)
  have := M.step y P
  unfold Sp at *
  omega

/-- Follow any sequence of exchanges of reachable jobs. -/
inductive Moves (M : Rank α) (P : Mask α) : Mask α → Prop
  | start : Moves M P P
  | step {Q R : Mask α} {x : α} (earlier : Moves M P Q)
      (enter : Sp M Q x) (sub : Sub R (add x Q))
      (same : M.r R = M.r Q) : Moves M P R

theorem rewind (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {P Q : Mask α} {x : α} (moves : Moves M P Q)
    (sp : Sp M Q x) : Sp M P x := by
  induction moves with
  | start => exact sp
  | step _ enter sub same ih => exact ih (back M xs full sub enter same sp)

/-- In a fixed slot, P is the original scheduled part of the
reachable set U. Each job in U is free somewhere along a path,
where it is spanned by the then scheduled reachable part. -/
theorem saturated (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P U : Mask α) (sub : Sub P U)
    (reach : ∀ x, U x → ∃ Q, Moves M P Q ∧ Sp M Q x) :
    M.r U = M.r P := by
  have h (ys : List α) :
      M.r (fun x => P x ∨ (x ∈ ys ∧ U x)) = M.r P := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      by_cases u : U x
      · obtain ⟨Q,m,s⟩ := reach x u
        have e := extendSpan (Q := fun z => P z ∨ (z ∈ ys ∧ U z))
          (fun _ p => Or.inl p) (rewind M xs full m s)
        rw [show (fun z => P z ∨ (z ∈ x::ys ∧ U z)) =
          add x (fun z => P z ∨ (z ∈ ys ∧ U z)) by
            funext z; simp only [List.mem_cons,add]; grind]
        exact e.trans ih
      · rw [show (fun z => P z ∨ (z ∈ x::ys ∧ U z)) =
          (fun z => P z ∨ (z ∈ ys ∧ U z)) by
            funext z; simp only [List.mem_cons]; grind]
        exact ih
  have e := h xs
  rwa [show (fun x => P x ∨ (x ∈ xs ∧ U x)) = U by
    funext x; simp [full]; exact sub x] at e

/-- Eligible labels among U form a chain of cuts. -/
def cut (job : σ → α) (release : σ → Nat) (U : Mask σ) (i : Nat) : Mask α :=
  fun x => ∃ z, U z ∧ job z = x ∧ release z ≤ i

theorem chain (job : σ → α) (release : σ → Nat) (U : Mask σ)
    {i j : Nat} (le : i ≤ j) : Sub (cut job release U i) (cut job release U j) := by
  rintro x ⟨z,u,e,a⟩
  exact ⟨z,u,e,Nat.le_trans a le⟩

theorem paid {job : σ → α} {release : σ → Nat} {U : Mask σ}
    (z : σ) (out : ¬cut job release U (release z) (job z)) : ¬U z :=
  fun u => out ⟨z,u,rfl,Nat.le_refl _⟩

/-- Jobs in U saturate the slots. All others run, and all jobs
outside their release cuts lie outside U. A matching upper bound
for the constructed chain forces equality. -/
theorem optimum {runs outside slots misses base : Nat}
    (count : runs = outside + slots) (paidJobs : misses ≤ outside)
    (upper : runs ≤ slots + misses) (_baseline : base ≤ runs) :
    runs - base = slots + misses - base ∧ outside = misses := by omega

/-- A relaxed winner missed by true greedy forces a charged row
at the prefix ending in that label. -/
theorem falsePositive {r h h' : Nat} (dominates : r ≤ h)
    (chosen : h < h') : 1 ≤ h'-r := by omega

/-- Repeating a row just gives an integer priority for the
corresponding error. Pick its cheapest representative. -/
theorem copies (cost : List Nat) (k : Nat) (h : ∀ x ∈ cost, k ≤ x) :
    cost.length*k ≤ cost.sum := by
  induction cost with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

/-- Each release row can be added or discarded for one unit of
penalty. This is the exact clipped loss on a known schedule cost. -/
theorem clip (gap : Nat) : min 1 gap = if gap = 0 then 0 else 1 := by
  split <;> omega

end LinearMatroid.QuotaSchedule
