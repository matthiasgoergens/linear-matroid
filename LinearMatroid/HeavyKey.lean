import LinearMatroid.Cover

/-! Moving a heavy key past a whole list. One ordinary rank can
register at most one change on the other labels. -/
namespace LinearMatroid.HeavyKey
variable {α : Type}

def change (M : Rank α) (x y : α) (S : Mask α) : Nat :=
  (M.r (add y S) - M.r S) - (M.r (add y (add x S)) - M.r (add x S))

def changes (M : Rank α) (x : α) (S : Mask α) : List α → Nat
  | [] => 0
  | y :: ys => change M x y S + changes M x (add y S) ys

theorem telescope (M : Rank α) (x : α) (S : Mask α) (ys : List α) :
    changes M x S ys + M.r S ≤ M.r (add x S) := by
  induction ys generalizing S with
  | nil => simpa [changes] using (M.step x S).1
  | cons y ys ih =>
    have a := ih (add y S)
    have b := M.step y S
    have c := M.step y (add x S)
    have d := M.diminish y S (add x S) (fun _ h => Or.inr h)
    have e : add x (add y S) = add y (add x S) := by
      funext z; simp [add,or_left_comm]
    rw [e] at a
    rw [changes,change]
    omega

theorem one (M : Rank α) (x : α) (S : Mask α) (ys : List α) :
    changes M x S ys ≤ 1 := by
  have := telescope M x S ys
  have := M.step x S
  omega

/-- Weight a change by the coefficient clipped to one. -/
theorem charge (rows : List (Rank α × Rat)) (x : α) (S : Mask α) (ys : List α)
    (lo : ∀ r ∈ rows, 0 ≤ r.2) :
    (rows.map fun r => r.2 * (changes r.1 x S ys : Rat)).sum ≤
    (rows.map Prod.snd).sum := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons r rs ih =>
    have a := ih (fun t h => lo t (List.mem_cons_of_mem _ h))
    have b := lo r (by simp)
    have c := one r.1 x S ys
    simp only [List.map_cons,List.sum_cons]
    rcases (show changes r.1 x S ys = 0 ∨ changes r.1 x S ys = 1 by omega) with e|e <;>
      rw [e] <;> push_cast <;> grind

theorem uniqueTight (k total overlap : Nat) (small : total < 8*k)
    (bound : overlap ≤ 6*k) (both : 7*k + 7*k ≤ total + overlap) : False := by omega

/-- Last k positions of a test distinguish the two capacities. -/
theorem tail (k j : Nat) (lo : 7*k ≤ j) (hi : j < 8*k) :
    min (7*k) (j+1) - min (7*k) j = 0 ∧
    min (8*k) (j+1) - min (8*k) j = 1 := by omega

end LinearMatroid.HeavyKey
