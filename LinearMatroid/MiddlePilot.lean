import LinearMatroid.TripleTrim
import LinearMatroid.TransversalNomination

/-! Two transversal assignments on a shared middle sample. -/
namespace LinearMatroid.MiddlePilot
open Classical TripleTrim Repair FreeRows TransversalNomination
noncomputable section
variable {α : Type}

/-- Compare the two ranks through a skipped item. If the new row
is absent from a maximum matching, the old rows already suffice. -/
theorem occupied (before old new : Nat) (used : Prop)
    (skip : old = before)
    (extend : before + 1 ≤ new)
    (reuse : ¬ used → new ≤ old) : used := by
  apply Classical.byContradiction
  intro h
  have := reuse h
  omega

def fork (X Z A K : Mask α) (w : α → Nat) (i j : α) :=
  X i ∧ Z j ∧ A i ∧ K j ∧
    ∃ x z, X x ∧ Z z ∧ ¬A x ∧ ¬K z ∧ w j ≤ w x ∧ w x < w z ∧ w z ≤ w i

/-- Left and right denote assignment to the same row with its coin
forced on. The two reserved sets come from the original coins. -/
theorem force {X Z A K F G left right : Mask α} {w : α → Nat}
    (cover : ∀ i j, X i → Z j → w j ≤ w i → A i ∨ K j)
    (high : ∀ u, rest X F u → ∃ i, left i ∧ X i ∧ w u ≤ w i)
    (low : ∀ v, rest Z G v → ∃ j, right j ∧ Z j ∧ w j ≤ w v)
    {x z : α} (bad : box X Z F G w x z) (a : ¬A x) (k : ¬K z) :
    ∃ i j, left i ∧ right j ∧ fork X Z A K w i j := by
  obtain ⟨hx,hz,⟨v,hv,r⟩,⟨u,hu,s⟩⟩ := bad
  obtain ⟨i,l,xi,c⟩ := high u hu
  obtain ⟨j,t,zj,d⟩ := low v hv
  have h : w x < w z := Nat.lt_of_not_ge fun e => (cover x z hx.1 hz.1 e).elim a k
  exact ⟨i,j,l,t,xi,zj,(cover i z xi hz.1 (by omega)).resolve_right k,
    (cover x j hx.1 zj (by omega)).resolve_left a,
    x,z,hx.1,hz.1,a,k,by omega,h,by omega⟩

/-- Count just the unsampled middles. The packing bound may
depend on the sample, with a common assignment for all its rows. -/
theorem transfer (c : Nat) (ys : List α) (nd : ys.Nodup)
    (bad paired : Mask α → Mask α) (budget : Mask α → Nat)
    (forceOn : ∀ S y, bad S y → ¬S y ∧ paired (add y S) y)
    (pack : ∀ S, count (fun y => S y ∧ paired S y) ys ≤ budget S) :
    massD c ys (fun S => count (bad S) ys) ≤ c * massD c ys budget := by
  have point (S : Mask α) (xs : List α) :
      count (bad S) xs + count (fun i => S i ∧ paired S i) xs ≤
        count (fun i => paired (add i S) i) xs := by
    induction xs with
    | nil => simp [count]
    | cons y l ih =>
      have u : bit (bad S y) + bit (S y ∧ paired S y) ≤ bit (paired (add y S) y) := by
        have := forceOn S y
        by_cases a : S y
        · rw [show add y S = S by funext z; simp [add]; grind]
          simp [bit,a,show ¬bad S y by grind]
        simp [bit,a]; grind
      simp only [count,List.map_cons,List.sum_cons] at *
      omega
  have h := mono c ys _ _ (fun S => point S ys)
  rw [plus,insertMass c ys nd paired ys (fun _ e => e),Nat.add_mul,Nat.one_mul] at h
  have := Nat.mul_le_mul_left c (mono c ys _ _ pack)
  omega

end
end LinearMatroid.MiddlePilot
