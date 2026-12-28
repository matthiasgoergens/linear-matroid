import LinearMatroid.CrossRelease

/-! Batches of unions of colour classes. A level adds two to the
witness size. The tests share only the pilot, never its hidden order. -/
namespace LinearMatroid.ColourTower
open CrossRelease
variable {α ι : Type}

def test (base : Mask α) (colour : α → ι) (ids : List ι) : Mask α :=
  fun i => base i ∨ colour i ∈ ids

/-- Every short witness is covered by one context and at most two more rows. -/
theorem cover (M : Rank α) (B base : Mask α) (colour : α → ι)
    (x : α) (tail J : List α) (k : Nat) (small : J.length ≤ k+2)
    (win : wins M B x tail (fun y => base y ∨ y ∈ J)) :
    ∃ ids : List ι, ids.length ≤ k ∧ ∃ D : List α, D.length ≤ 2 ∧
      wins M B x tail (fun y => test base colour ids y ∨ y ∈ D) := by
  refine ⟨(J.take k).map colour, by simp; omega, J.drop k, by simp; omega, ?_⟩
  apply mono M B x tail _ win
  intro y a
  rcases a with b | m
  · exact .inl (.inl b)
  · have split : y ∈ J.take k ++ J.drop k := by simpa using m
    exact (List.mem_append.mp split).imp_left fun h =>
      Or.inr (List.mem_map.mpr ⟨y,h,rfl⟩)

/-- Cross-release intersection at arbitrary level. -/
theorem intersect (M : Rank α) (B : Mask α) (x : α) (tail rows : List α)
    (u v : Word) (hu : u.length = rows.length) (hv : v.length = rows.length)
    (k : Nat) (win : wins M B x tail (part rows u true))
    (miss : ∀ J : List α, J.length ≤ k →
      ¬ wins M B x tail (fun y => part rows v false y ∨ y ∈ J)) :
    k+1 ≤ common u v := by
  obtain ⟨e,h⟩ := shared rows u v hu hv
  apply Nat.le_of_not_gt
  intro bad
  exact miss (meet rows u v) (by omega) (mono M B x tail h win)

/-- The number of contexts consumes k powers of the new sampling rate,
leaving one power to pay for the old pilot and the desired precision. -/
theorem scale (a m k budget : Nat) (enough : budget * a^k ≤ m) :
    budget * m^k * a^k ≤ m^(k+1) := by
  rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ m]
  exact Nat.mul_le_mul_right _ enough

/-- In units where B ≤ t^d, stopping at n/t^(d-j) pays the cost
of a call on at most n/t^(d-j+1) keys. -/
theorem price (t d j n w out : Nat) (pos : 0 < t) (hd : 1 ≤ d)
    (prev : w * t^(j+1) ≤ n) (stop : n ≤ out * t^j) :
    w * t^d ≤ out * t^(d-1) := by
  have e : w * t ≤ out := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pos (n := j))
    rw [Nat.mul_assoc, Nat.mul_comm t, ← Nat.pow_succ]
    exact Nat.le_trans prev stop
  calc
    w * t^d = w * t * t^(d-1) := by
      rw [Nat.mul_assoc, ← Nat.pow_succ', show (d-1).succ = d by omega]
    _ ≤ _ := Nat.mul_le_mul_right _ e

end LinearMatroid.ColourTower
