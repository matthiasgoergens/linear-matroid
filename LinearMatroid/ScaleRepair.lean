import LinearMatroid.SquareRepair

/-! Finite multiscale repair. Expected counts may all be scaled by
a common denominator. No independence between siblings is needed. -/
namespace LinearMatroid.ScaleRepair
open Freeze
variable {α : Type}

def conn (M : Rank α) (A B : Mask α) := M.r A + M.r B - M.r (join A B)

theorem deletion (M : Rank α) (A B : Mask α) (x : α) :
    conn M A B ≤ conn M (add x A) B ∧
    conn M (add x A) B ≤ conn M A B + 1 := by
  have hd := M.diminish x A (join A B) (fun _ => Or.inl)
  have ha := M.step x A
  have hj := M.step x (join A B)
  unfold conn
  rw [show join (add x A) B = add x (join A B) by funext z; simp [join,add,or_assoc]]
  omega

theorem contraction (M : Rank α) (A B : Mask α) (x : α) :
    let after := M.r (add x A) + M.r (add x B) -
      (M.r (add x (join A B)) + M.r (add x (fun _ => False)))
    after ≤ conn M (add x A) B ∧ conn M (add x A) B ≤ after + 1 := by
  have hd := M.diminish x (fun _ => False) B (fun _ h => False.elim h)
  have hb := M.step x B
  have he := M.step x (fun _ => False)
  have hz := M.zero
  unfold conn
  rw [show join (add x A) B = add x (join A B) by funext z; simp [join,add,or_assoc]]
  dsimp
  omega

theorem step (D j W W' e K : Nat)
    (size : 2*D*W' ≤ W + 16*D*D*e)
    (err : e ≤ 2*4^j*K) :
    2*(D^(j+1)*W') ≤ D^j*W + 32*D*D*((4*D)^j*K) := by
  have h := Nat.mul_le_mul_left (D^j)
    (Nat.le_trans size (Nat.add_le_add_left (Nat.mul_le_mul_left (16*D*D) err) W))
  rw [Nat.pow_succ,Nat.mul_pow,show (32:Nat) = 16*2 by decide]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
  omega

/-- Include the final sorted level. One fee per nonterminal level. -/
theorem telescope (w : Nat → Nat) (fees : List Nat)
    (step : ∀ i, i < fees.length → 2*w (i+1) ≤ w i + fees[i]!) :
    ((List.range (fees.length+1)).map w).sum + w fees.length ≤
      2*w 0 + fees.sum := by
  induction fees generalizing w with
  | nil => simp; omega
  | cons f fs ih =>
    have first := step 0 (by simp)
    simp at first
    have tail := ih (fun i => w (i+1)) (by
      intro i hi
      simpa using step (i+1) (by simp [hi]))
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      List.sum_cons]
    simp only [Nat.zero_add] at tail
    change w 0 + ((List.range (fs.length+1)).map (fun i => w (i+1))).sum +
      w (fs.length+1) ≤ _
    omega

end LinearMatroid.ScaleRepair
