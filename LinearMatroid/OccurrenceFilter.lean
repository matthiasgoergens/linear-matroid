import LinearMatroid.LabelFilter

namespace LinearMatroid.OccurrenceFilter
open Classical LocalOrder SampleCut LabelFilter Freeze
noncomputable section
variable {α β : Type}

/-- Keep all greedy jumps within a label, in fixed occurrence order,
over the sampled cheaper blocks. -/
def count (M : Rank β) (key : β → α) (S : Mask α) : List α → Nat
  | [] => 0
  | x::t =>
    let A := liftSet key (seen S t)
    (M.r (join A (bucket key x)) - M.r A) + count M key S t

private theorem gainEq (M : Rank β) (ys : List β) (full : ∀ y, y ∈ ys)
    (A X : Mask β) :
    M.r A + tally (pick M A X) ys = M.r (join A X) := by
  have h := total M A X ys
  rw [show pool A X ys = join A X by funext y; simp [pool,join,seen,full]] at h
  exact h

/-- A pessimistic superset of the actual cheaper basis elements
suffices whenever the block gain is unchanged. -/
theorem canonical (M : Rank β) (ys : List β) (full : ∀ y, y ∈ ys)
    (A B X : Mask β) (sub : Sub A B)
    (same : M.r (join A X) + M.r B = M.r (join B X) + M.r A) :
    ∀ y t, (∃ p, ys = p ++ y::t) → (pick M B X y t ↔ pick M A X y t) := by
  apply exact_at
  · intro y t _ h
    exact ⟨h.1, Rank.smaller (fun z u => Or.imp (sub z) id u) h.2⟩
  · have := gainEq M ys full A X
    have := gainEq M ys full B X
    omega

/-- Exact fair-sample identity, with no bound on bucket sizes. -/
theorem identity (M : Rank β) (ys : List β) (all : ∀ y, y ∈ ys) (key : β → α) (xs : List α)
    (full : ∀ x, x ∈ xs) (l : List α) (nd : l.Nodup) :
    mass xs (fun S => count M key S l) =
    2 * mass xs (fun S => M.r (liftSet key (seen S l))) := by
  induction l with
  | nil =>
    have eq (S : Mask α) : liftSet key (seen S []) = fun _ => False := by
      funext z; simp [liftSet,seen]
    simp only [count,eq,M.zero]
    clear full
    have z : mass xs (fun _ => 0) = 0 := by induction xs <;> simp_all [mass]
    rw [z]
  | cons x t ih =>
    obtain ⟨fresh,ndt⟩ := List.nodup_cons.mp nd
    let A := fun S => liftSet key (seen S t)
    let g := fun S => M.r (join (A S) (bucket key x)) - M.r (A S)
    let f := fun S => if S x then g S else 0
    have fair : g = fun S => f S + f (SampleCut.flip x S) := by
      funext S
      have eq : A (SampleCut.flip x S) = A S := by
        funext y
        by_cases e : key y = x <;> simp [A,liftSet,seen,SampleCut.flip,e,fresh]
      unfold f g
      rw [eq]
      by_cases e : S x <;> simp [SampleCut.flip,e]
    have h (S : Mask α) : M.r (liftSet key (seen S (x::t))) =
        f S + M.r (A S) := by
      by_cases e : S x
      · have eq : liftSet key (seen S (x::t)) = join (A S) (bucket key x) := by
          funext y
          by_cases z : key y = x <;> simp [A,liftSet,seen,bucket,join,e,z]
        rw [eq]
        simp only [f,e,↓reduceIte,g]
        have := gainEq M ys all (A S) (bucket key x)
        omega
      · have eq : liftSet key (seen S (x::t)) = A S := by
          funext y
          by_cases z : key y = x <;> simp [A,liftSet,seen,e,z]
        simp [eq,f,e]
    change mass xs (fun S => g S + count M key S t) = _
    simp only [h,linear]
    rw [fair,linear,symmetry xs x (full x) f,ih ndt]
    unfold A
    omega

end
end LinearMatroid.OccurrenceFilter

namespace LinearMatroid.OccurrenceFilter
open Classical
noncomputable section
variable {α : Type}

/-- Removing essential blocks costs at least one unit apiece, even
when other blocks are also removed. No upper bound on increments. -/
theorem lost (r : Mask α → Nat)
    (mono : ∀ A B, Sub A B → r A ≤ r B)
    (dr : ∀ A B x, Sub A B → r (add x B) + r A ≤ r (add x A) + r B)
    (S T : Mask α) (sub : Sub T S) (xs : List α) (nd : xs.Nodup)
    (critical : ∀ x ∈ xs, S x ∧ ¬ T x ∧ r (fun y => S y ∧ y ≠ x) < r S) :
    r T + xs.length ≤ r S := by
  induction xs generalizing T with
  | nil => exact mono T S sub
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨sx,tx,drop⟩ := critical x (by simp)
    let D := fun y => S y ∧ y ≠ x
    have e : add x D = S := by
      funext y
      by_cases h : y = x <;> simp [add,D,h,sx]
    have gain := dr T D x (by
      intro y h
      exact ⟨sub y h, fun q => tx (q ▸ h)⟩)
    rw [e] at gain
    have le := ih (add x T) (by
      intro y h
      rcases h with h|h
      · exact h.symm ▸ sx
      · exact sub y h) tail (by
      intro y h
      obtain ⟨a,b,c⟩ := critical y (by simp [h])
      exact ⟨a, fun p => p.elim (fun eq => fresh (eq ▸ h)) b,c⟩)
    change r D < r S at drop
    simp only [List.length_cons]
    omega

end
end LinearMatroid.OccurrenceFilter
