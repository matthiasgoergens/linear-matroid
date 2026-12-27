import LinearMatroid.IdealGap
import LinearMatroid.RankColours

/-! A one-sided rank gap on ideals gives a dominating rank with exactly
the capped auxiliary prefix formula. See IDEAL_LIFT.md. -/
namespace LinearMatroid.IdealLift
open Classical SwapComponents IdealGap
variable {α : Type}

private theorem bounds (xs : List α) (A B : Mask α) :
    sizeOfMask A xs ≤ sizeOfMask B xs + sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ B y) xs ∧
    sizeOfMask (fun y => A y ∧ B y) xs +
      sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ B y) xs = sizeOfMask A xs ∧
    sizeOfMask (fun y => A y ∨ B y) xs + sizeOfMask (fun y => A y ∧ B y) xs =
      sizeOfMask A xs + sizeOfMask B xs := by
  induction xs with
  | nil => simp [sizeOfMask,tally]
  | cons x xs ih =>
    simp only [sizeOfMask,tally,allItems] at *
    grind

private theorem subCap (a b u i x y w z d k : Nat)
    (sub : u+i ≤ a+b) (modu : w+z = x+y)
    (ax : a+z ≤ i+x) (by' : b+z ≤ i+y)
    (ia : i ≤ a) (ib : i ≤ b) (zx : z ≤ x) (zy : z ≤ y) :
    min k (min w (u+d)) + min k (min z (i+d)) ≤
    min k (min x (a+d)) + min k (min y (b+d)) := by
  omega

theorem lift (M R : Rank α) (p : α → α → Prop) (xs : List α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) (d : Nat)
    (gap : ∀ I, ideal p I → M.r I ≤ R.r I + d) :
    ∃ N : Rank α, (∀ A, M.r A ≤ N.r A) ∧
      (∀ I, ideal p I →
        N.r I = min (M.r allItems) (min (sizeOfMask I xs) (R.r I + d))) := by
  let f := fun I => min (M.r allItems) (min (sizeOfMask I xs) (R.r I + d))
  have zero : sizeOfMask (fun _ => False) xs = 0 := by
    clear gap full nd
    induction xs <;> simp_all [sizeOfMask,tally]
  have rel (A B : Mask α) : R.r A + sizeOfMask (cap A B) xs ≤
      R.r (cap A B) + sizeOfMask A xs := by
    have g := lip R xs full A (cap A B)
    rw [show (fun y => A y ∧ allItems y ∧ ¬ cap A B y) =
      (fun y => A y ∧ allItems y ∧ ¬ B y) by funext y; simp [cap]; grind] at g
    have h := (bounds xs A B).2.1
    unfold cap at *
    omega
  have sub (A B : Mask α) : f (cup A B) + f (cap A B) ≤ f A + f B := by
    have rev := rel B A
    rw [show cap B A = cap A B by funext y; simp [cap,and_comm]] at rev
    refine subCap _ _ _ _ _ _ _ _ _ _ (Posterior.rankSubmod R xs full A B)
      (bounds xs A B).2.2 (rel A B) rev ?_ ?_ ?_ ?_
    · exact RankColours.monotone R xs full (fun _ h => h.1)
    · exact RankColours.monotone R xs full (fun _ h => h.2)
    · exact Nat.le.intro ((bounds xs A B).2.1)
    · rw [show cap A B = cap B A by funext y; simp [cap,and_comm]]
      exact Nat.le.intro ((bounds xs B A).2.1)
  have unit (A B : Mask α) :
      f A ≤ f B + sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ B y) xs := by
    have := (bounds xs A B).1
    have := lip R xs full A B
    unfold f
    omega
  obtain ⟨N,agree,_,_,attain⟩ := IdealExtension.extend (ideal p) f xs allItems nd
    (by unfold ideal; simp) (fun _ _ a b => idealsCup a b)
    (fun _ _ a b => idealsCap a b) (by simp [f,zero])
    (fun A B _ _ => sub A B) (fun A B _ _ => unit A B)
  refine ⟨N,?_,agree⟩
  intro A
  obtain ⟨I,hi,eq⟩ := attain A
  have g := gap I hi
  have t := RankColours.monotone M xs full (U := I) (V := allItems) (fun _ _ => trivial)
  have c := lip M xs full I (fun _ => False)
  rw [M.zero, show (fun y => I y ∧ allItems y ∧ ¬ False) = I by funext y; simp [allItems]] at c
  have := lip M xs full A I
  unfold f at eq
  omega
end LinearMatroid.IdealLift
