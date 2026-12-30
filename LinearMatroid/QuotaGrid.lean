import Std

/-! A different copy multiplicity for each public quota interval. -/
namespace LinearMatroid.QuotaGrid

theorem collision (D : Nat) (f : Nat → Nat) (small : ∀ i, f i < D) :
    ∃ i j, i < j ∧ j ≤ D ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have aux (xs : List Nat) (nd : xs.Nodup) (bd : ∀ i ∈ xs, i ≤ D) :
      (xs.map f).Nodup := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_, ih rest (fun j hj => bd j (by simp [hj]))⟩
      intro h
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
      rcases Nat.lt_trichotomy i j with l|e|r
      · exact no ⟨i,j,l,bd j (by simp [hj]),eq.symm⟩
      · exact fresh (e.symm ▸ hj)
      · exact no ⟨j,i,r,bd i (by simp),eq⟩
  have nd := aux (List.range (D+1)) List.nodup_range
    (fun i hi => by have := List.mem_range.mp hi; omega)
  have sub : (List.range (D+1)).map f ⊆ List.range D := by
    intro y h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (small i)
  have := List.Nodup.length_le_of_subset nd sub
  simp at this; omega

/-- For the rational x = a/(D*m) in [0,1], find a denominator q ≤ D
with |qx-p| < 1/D. Any rational can be scaled to this form. -/
theorem approximate (D m a : Nat) (d : 0 < D) (hm : 0 < m) (ha : a ≤ D*m) :
    ∃ p q : Nat, 0 < q ∧ q ≤ D ∧ p ≤ q ∧
      q*a < p*(D*m)+m ∧ p*(D*m) < q*a+m := by
  let b := D*m
  have hb : 0 < b := Nat.mul_pos d hm
  have mb : m ≤ b := by simpa [b] using Nat.mul_le_mul_right m d
  let f := fun i => (i*a % b)/m
  have small (i : Nat) : f i < D :=
    (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mod_lt _ hb)
  obtain ⟨i,j,lt,le,e⟩ := collision D f small
  let q := j-i
  let p := j*a/b-i*a/b
  have hj := Nat.div_add_mod (j*a) b
  have hi := Nat.div_add_mod (i*a) b
  have rj := Nat.div_add_mod (j*a%b) m
  have ri := Nat.div_add_mod (i*a%b) m
  have mj := Nat.mod_lt (j*a%b) hm
  have mi := Nat.mod_lt (i*a%b) hm
  have eq := congrArg (m * ·) e
  unfold f at eq
  have l := Nat.mul_le_mul_right a (Nat.le_of_lt lt)
  have dl : i*a/b ≤ j*a/b := Nat.div_le_div_right l
  have u : q*a < p*b + m ∧ p*b < q*a + m := by
    unfold q p
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm (j*a/b),Nat.mul_comm (i*a/b)]
    have := Nat.mul_le_mul_left b dl
    omega
  have pq : p ≤ q := by
    have pa := Nat.mul_le_mul_left q ha
    change q*a ≤ q*b at pa
    by_cases h : p ≤ q
    · exact h
    have z := Nat.mul_le_mul_right b (show q+1 ≤ p by omega)
    rw [Nat.add_mul,Nat.one_mul] at z
    omega
  exact ⟨p,q,by unfold q; omega,by unfold q; omega,pq,u⟩

/-- A partly seen interior block saves at least one copy, even when
its proposed quota is rounded, after paying the absolute discrepancy. -/
theorem splitSaving (q p g a s : Nat) (lo : 0 < p) (hi : p < q)
    (nonempty : 0 < s) (proper : s < g) :
    q*(a-s) + 1 ≤ p*(g-s) + (q*a - p*g) := by
  by_cases h : a ≤ s
  · rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
    have := Nat.mul_pos lo (show 0 < g-s by omega)
    omega
  · have := Nat.mul_lt_mul_of_pos_right hi nonempty
    have := Nat.mul_le_mul_left q (show s ≤ a by omega)
    rw [Nat.mul_sub, Nat.mul_sub]
    omega

/-- Restricting a block to g-r labels clips the quota by at most r.
The scaled discrepancy increases by at most q*r. -/
theorem clip (q p g a r : Nat) (hp : p ≤ q) (ha : a ≤ g) (hr : r ≤ g) :
    let u := q * min a (g-r)
    let v := p * (g-r)
    u-v + (v-u) ≤ (q*a-p*g) + (p*g-q*a) + q*r := by
  have := Nat.mul_le_mul_right r hp
  have := Nat.mul_le_mul_left q ha
  have := Nat.mul_le_mul_left q hr
  dsimp only
  rw [Nat.mul_sub]
  by_cases h : a ≤ g-r
  · rw [Nat.min_eq_left h]; omega
  · have t := Nat.mul_le_mul_left q (show g-r ≤ a by omega)
    rw [Nat.mul_sub] at t
    rw [Nat.min_eq_right (by omega : g-r ≤ a), Nat.mul_sub]
    omega

end LinearMatroid.QuotaGrid
