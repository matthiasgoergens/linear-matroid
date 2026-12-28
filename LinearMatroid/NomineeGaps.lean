import LinearMatroid.SwingInsert

/-! Truncated gap potentials for random prefix sizes. We count all
orders of the rows, with the state indexed by the rows still frozen. -/
namespace LinearMatroid.NomineeGaps
open PermCount SwingInsert

def gain (d s a : Nat) := min a d + min (s-a) d - min s d

theorem split (d s a : Nat) (h : a ≤ s) :
    min s d + gain d s a = min a d + min (s-a) d := by
  unfold gain; omega

/-- At most two boundary strips are lost, even if every position in
the gap has a nominee. Positions are measured from the left endpoint. -/
theorem outside (d s : Nat) (xs : List Nat) (nd : xs.Nodup)
    (valid : ∀ a ∈ xs, a < s)
    (edge : ∀ a ∈ xs, a < d ∨ s-a < d) :
    xs.length ≤ 2*d := by
  have sub : xs ⊆ List.range d ++ (List.range d).map (s - ·) := by
    intro a ha
    apply List.mem_append.mpr
    rcases edge a ha with l|r
    · exact Or.inl (List.mem_range.mpr l)
    · exact Or.inr (List.mem_map.mpr ⟨s-a,List.mem_range.mpr r,by have := valid a ha; omega⟩)
  have h := nd.length_le_of_subset sub
  simp at h
  omega

theorem gap (d s : Nat) (xs : List Nat) (nd : xs.Nodup)
    (valid : ∀ a ∈ xs, a < s) (large : 4*d ≤ xs.length) :
    d * xs.length ≤ 2 * (xs.map (gain d s)).sum := by
  let b := fun a : Nat => decide (a < d ∨ s-a < d)
  have bad := outside d s (xs.filter b) (nd.filter _)
    (fun a ha => valid a (List.mem_filter.mp ha).1)
    (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
  have aux (l : List Nat) : d*l.length ≤ d*(l.filter b).length +
      (l.map (gain d s)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
      split
      · rw [List.length_cons,Nat.mul_succ]; omega
      · have h : gain d s a = d := by unfold b gain at *; simp_all; omega
        omega
  have := Nat.mul_le_mul_left d (show 2*(xs.filter b).length ≤ xs.length by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc] at this
  have := aux xs
  omega

variable {α : Type} [DecidableEq α]

/-- Total reward at all proper prefixes of every permutation. -/
def bill (cost : List α → Nat) : Nat → List α → Nat
  | 0, _ => 0
  | j+1, xs => fact (j+1)*cost xs + (xs.map fun i => bill cost j (xs.erase i)).sum

/-- V is the remaining potential up to the cap. The charge on a
state is bounded by the sum of drops over all possible next rows. -/
theorem walk (V cost : List α → Nat) (D : Nat)
    (pay : ∀ xs : List α, xs.Nodup →
      cost xs + D*(xs.map fun i => V (xs.erase i)).sum ≤ D*xs.length*V xs)
    (j : Nat) (xs : List α) (nd : xs.Nodup) (len : xs.length = j) :
    bill cost j xs ≤ fact j * (D*j*V xs) := by
  induction j generalizing xs with
  | zero => simp [bill]
  | succ j ih =>
    rw [bill]
    have children := sum_le xs (fun i => bill cost j (xs.erase i))
      (fun i => V (xs.erase i) * (fact (j+1)*D)) (by
        intro i hi
        have e : (xs.erase i).length = j := by rw [List.length_erase_of_mem hi,len]; omega
        apply Nat.le_trans (ih _ (nd.erase i) e)
        rw [fact]
        have h := Nat.mul_le_mul_left (fact j * D * V (xs.erase i)) (Nat.le_succ j)
        simpa only [Nat.succ_eq_add_one,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h)
    rw [scale] at children
    apply Nat.le_trans (Nat.add_le_add_left children _)
    have h := pay xs nd
    rw [len] at h
    apply Nat.le_trans _ (Nat.mul_le_mul_left (fact (j+1)) h)
    rw [Nat.mul_add]
    exact Nat.le_of_eq (by ac_rfl)

end LinearMatroid.NomineeGaps
