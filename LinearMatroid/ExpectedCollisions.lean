import LinearMatroid.CollisionStep
import LinearMatroid.SortedSample
import LinearMatroid.SampleMass

namespace LinearMatroid.Runnable.TerminalPartition
open SampleMass

variable {w : Nat → Nat} {E : List Nat}

theorem initial_gap (q : Nat) (sorted : E.Pairwise (fun x y => w x < w y)) :
    mass q (fun s => before w s E) E ≤ (q+1)^E.length*q := by
  induction E with
  | nil => simp [mass,before]
  | cons x E ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp sorted
    rw [mass,List.length_cons,Nat.pow_succ]
    have step := mono q (fun s => before w s (x::E)) (fun s => 1 + before w s E) E
      (fun _ h => Nat.le_of_eq (before_skip lo h.subset))
    rw [SampleMass.add,const,Nat.mul_one] at step
    have hit := mono q (fun s => before w (x :: s) (x::E)) (fun _ => 0) E
      (fun _ _ => Nat.le_of_eq (before_hit lo _))
    rw [const,Nat.mul_zero] at hit
    have bound : mass q (fun s => before w s (x::E)) E ≤ (q+1)^E.length*(q+1) := by
      rw [Nat.mul_succ]
      have := ih tail
      omega
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ bound) hit)
    rw [Nat.add_zero,Nat.mul_comm q]
    exact Nat.le_refl _

private theorem in_order (q : Nat) (sorted : E.Pairwise (fun x y => w x < w y)) :
    mass q (fun s => collisions w s E) E ≤ (q+1)^E.length*((1+2*q)*E.length) := by
  induction E with
  | nil => simp [mass,collisions]
  | cons x E ih =>
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp sorted
    let D := fun s => collisions w s E + 1 + 2 * before w s E
    have step := mono q (fun s => collisions w s (x::E)) D E
      (fun _ h => Nat.le_of_eq (collision_step lo h.subset))
    have hit := mono q (fun s => collisions w (x::s) (x::E)) D E
      (fun s h => Nat.le_of_eq ((collision_hit lo s).trans (collision_step lo h.subset)))
    have bound : mass q D E ≤ (q+1)^E.length*((1+2*q)*(x::E).length) := by
      unfold D
      rw [SampleMass.add,SampleMass.add,const,SampleMass.scale,Nat.mul_one,List.length_cons,Nat.mul_succ,Nat.mul_add,
        Nat.mul_add _ 1,Nat.mul_one,Nat.mul_left_comm _ 2]
      have := ih tail
      have := initial_gap q tail
      omega
    rw [mass]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ step) hit)
    rw [← Nat.succ_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ bound)
    rw [← Nat.mul_assoc, Nat.mul_comm (q+1) ((q+1)^E.length), ← Nat.pow_succ]
    exact Nat.le_refl _

/-- The sample distribution is independent of the weight order. Sorting
the ground list below is a reindexing of the proof's finite sum. -/
theorem expected_collisions (q : Nat) (nd : E.Nodup)
    (inj : ∀ x y, w x = w y → x = y) :
    mass q (fun s => collisions w s E) E ≤ (q+1)^E.length*((1+2*q)*E.length) := by
  obtain ⟨p,sorted⟩ := sorted_sample (w := w) (lt := fun x y => decide (w x < w y))
    (fun _ _ => rfl) inj nd
  have h := in_order q sorted
  rw [p.length_eq,perm q _ (fun _ _ hp => collisions_perm w hp (.refl _)) p] at h
  exact Nat.le_trans (mono q _ _ _ (fun _ _ =>
    Nat.le_of_eq (collisions_perm w (.refl _) p.symm))) h

end LinearMatroid.Runnable.TerminalPartition
