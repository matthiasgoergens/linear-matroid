import LinearMatroid.Posterior
import LinearMatroid.ShiftPairs

/-! Padded target exposure for a single capped query. -/
namespace LinearMatroid.CapBarrier
open Freeze
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include full

/-- Bound the rank of the target columns S over the early auxiliary
rows C, when a larger set P has low rank over those rows. -/
theorem early {C S P : Mask α} (c : Sub C P) (s : Sub S P)
    (t : Nat) (h : M.r P ≤ M.r C + t) :
    M.r (join C S) ≤ M.r C + t := by
  have b := LocalOrder.total M (join C S) P xs
  have e : LocalOrder.pool (join C S) P xs = P := by
    funext x
    simp only [LocalOrder.pool,seen,full,true_and]
    exact propext ⟨fun u => u.elim (fun v => v.elim (c x) (s x)) id,Or.inr⟩
  rw [e] at b
  omega

/-- If U consists of the late auxiliary outsiders and Y is the set
of target rows, duality evaluates the projection U ∪ Y using rank
on its complement P. P is contained in the full prefix F augmented
by the late auxiliary rows L. The two full surpluses need not agree. -/
theorem reverseProjection (dual : Rank α) (U Y P F L : Mask α)
    (u y a l : Nat)
    (eq : dual.r (join U Y) + M.r allItems = u + y + M.r P)
    (basis : M.r allItems = a + y + l)
    (inc : Sub P (join F L))
    (cost : M.r (join F L) ≤ M.r F + l) :
    dual.r (join U Y) + a ≤ M.r F + u := by
  have b := LocalOrder.total M P (join F L) xs
  have e : LocalOrder.pool P (join F L) xs = join F L := by
    funext x
    simp only [LocalOrder.pool,seen,full,true_and]
    exact propext ⟨fun h => h.elim (inc x) id, Or.inr⟩
  rw [e] at b
  omega

/-- C and D are subsets of the same basis. -/
theorem meet (C D S : Mask α) (a b : Nat)
    (ind : M.r (join C D) + M.r (fun x => C x ∧ D x) = M.r C + M.r D)
    (l : M.r (join C S) ≤ M.r C + a)
    (r : M.r (join D S) ≤ M.r D + b) :
    M.r (join (fun x => C x ∧ D x) S) ≤ M.r (fun x => C x ∧ D x) + (a+b) := by
  have h := Posterior.rankSubmod M xs full (join C S) (join D S)
  have e : (fun x => join C S x ∧ join D S x) = join (fun x => C x ∧ D x) S := by
    funext x; simp only [join]; apply propext; grind only
  rw [e] at h
  have m := LocalOrder.total M (join C D) S xs
  have eq : LocalOrder.pool (join C D) S xs = join (join C S) (join D S) := by
    funext x; simp only [join,LocalOrder.pool,seen,full]; apply propext; grind only
  rw [eq] at m
  omega

omit full in
/-- Any middle winner still raises rank over the common contraction
and all early target outsiders. -/
theorem candidate {x : α} {C S P : Mask α} (c : Sub C P) (s : Sub S P)
    (win : M.r P < M.r (add x P)) :
    M.r (join C S) < M.r (add x (join C S)) :=
  Rank.smaller (fun y h => h.elim (c y) (s y)) win

/-- Apply the rank bound over any family of shifts.
Independence is used through modularity on subsets of B. -/
theorem common (B S : Mask α) (ind : ∀ C D, Sub C B → Sub D B →
    M.r (join C D) + M.r (fun x => C x ∧ D x) = M.r C + M.r D)
    (cs : List (Mask α)) (t : Nat)
    (small : ∀ C ∈ cs, Sub C B ∧ M.r (join C S) ≤ M.r C + t) :
    let A : Mask α := fun x => B x ∧ ∀ C ∈ cs, C x
    M.r (join A S) ≤ M.r A + cs.length*t + (M.r (join B S) - M.r B) := by
  induction cs with
  | nil =>
    have e : (fun x => B x ∧ ∀ C ∈ ([] : List (Mask α)), C x) = B := by funext x; simp
    simp only [e,List.length_nil,Nat.zero_mul]; omega
  | cons C cs ih =>
    let D : Mask α := fun x => B x ∧ ∀ U ∈ cs, U x
    have h := ih (fun U u => small U (by simp [u]))
    have a := small C (by simp)
    have e : (fun x => B x ∧ ∀ U ∈ C::cs, U x) = (fun x => C x ∧ D x) := by
      funext x; simp only [List.forall_mem_cons,D,and_left_comm]
    have b := meet M xs full C D S t (cs.length*t + (M.r (join B S) - M.r B))
      (ind C D a.1 (fun _ p => p.1)) a.2 (by rw [← Nat.add_assoc]; exact h)
    simp only [e,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end LinearMatroid.CapBarrier
