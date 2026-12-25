import Std

/-! Pure median levels may start at different recursion depths in the
same hidden block. Bound their total active volume by witness distances. -/
namespace LinearMatroid.PureVolume

/-- A buffer records its span in the original block and the original
distances to the stopping witnesses of its active labels. -/
structure Buffer where
  span : Nat
  distances : List Nat

def far (m j : Nat) (b : Buffer) : Nat :=
  if m ≤ b.span * 2^j then b.distances.length else 0

theorem layer (m j : Nat) (bs : List Buffer)
    (small : ∀ b ∈ bs, b.distances.length * (2^j * 2^j) ≤ m) :
    (bs.map (far m j)).sum * 2^j ≤ (bs.map Buffer.span).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h := small b (by simp)
    have t := ih (fun c hc => small c (by simp [hc]))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    refine Nat.add_le_add ?_ t
    unfold far
    split
    · rename_i hs
      exact Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc]; exact Nat.le_trans h hs)
        (Nat.pow_pos (by decide : 0 < 2))
    · simp

/-- A label outside a far buffer has a short witness distance. -/
theorem near {m j d : Nat} {b : Buffer} (h : b.span * 2^j < m)
    (mem : d ∈ b.distances) (inside : ∀ x ∈ b.distances, x ≤ b.span)
    {k : Nat} (scale : m ≤ d * 2^k) : j < k := by
  apply Nat.lt_of_not_ge
  intro hn
  have := Nat.mul_le_mul (inside d mem)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ j by omega))
  omega

/-- Group the even and odd layers in pairs, starting at scale s. -/
theorem series (m s : Nat) (hs : 0 < s) (pairs : List Nat)
    (bound : ∀ i, i < pairs.length → pairs[i]! * (s * 2^i) ≤ 2*m) :
    pairs.sum * s ≤ 4*m := by
  induction pairs generalizing s with
  | nil => simp
  | cons p ps ih =>
    have head := bound 0 (by simp)
    simp at head
    have tail := ih (s*2) (by omega) (by
      intro i hi
      have e := bound (i+1) (by simp [hi])
      simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using e)
    rw [List.sum_cons,Nat.add_mul]
    rw [← Nat.mul_assoc] at tail
    omega

/-- Each near incidence consumes one of two slots at a scale below k. -/
theorem slots (k : Nat) (visits : List Nat) (nd : visits.Nodup)
    (small : ∀ d ∈ visits, d/2 < k) : visits.length ≤ 2*k := by
  have h : visits ⊆ List.range (2*k) := by
    intro d hd
    exact List.mem_range.mpr (by have := small d hd; omega)
  simpa using nd.length_le_of_subset h

/-- All counts in common units of expectation. Each non-root visit
comes from a pure active or mixed piece in the parent. -/
theorem volume (n visits mixed active scales : Nat)
    (flow : visits ≤ n + mixed + active) (risk : 5*mixed ≤ visits)
    (pureBill : active ≤ 4*n + 2*scales) :
    4*visits ≤ 25*n + 10*scales := by omega

end LinearMatroid.PureVolume
