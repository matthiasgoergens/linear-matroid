import LinearMatroid.RoundDefect

/-! Replacing an unknown quotient by contractions of actual reference rows. -/
namespace LinearMatroid.RowErasure
open HiddenFrame PrefixRows
open Freeze (join)
variable {α : Type}

theorem saturated (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (E Z : Mask α) (top : ∀ y, E y)
    (sat : M.r Z + N.r E = M.r E + N.r Z)
    (P X : Mask α) :
    gain M (join Z P) X = gain N (join Z P) X := by
  have eq (Y : Mask α) (s : Sub Z Y) :
      M.r Y + N.r E = M.r E + N.r Y := by
    have := monotone M N xs full quot s
    have := monotone M N xs full quot (X := Y) (Y := E) (fun y _ => top y)
    omega
  have := eq (join Z P) (fun _ u => Or.inl u)
  have := eq (join (join Z P) X) (fun _ u => Or.inl (Or.inl u))
  unfold gain; omega

theorem transfer (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (E Z : Mask α) (top : ∀ y, E y)
    (sat : M.r Z + N.r E = M.r E + N.r Z)
    (P B : Mask α) (d : Nat)
    (ok : width N (join Z P) B d) : width M (join Z P) B d := by
  intro t nd sub h
  apply ok t nd sub
  unfold circuit at *
  simp only [saturated M N xs full quot E Z top sat P] at h
  exact h

/-- Fundamental circuits for all omitted rows cover the entire defect
when Z is their union and their basis endpoints span the omitted rows. -/
theorem erasureSize (z : List α) (cs : List (List α)) (d h : Nat)
    (nd : z.Nodup) (covered : z ⊆ cs.flatten)
    (count : cs.length = h) (short : ∀ c ∈ cs, c.length ≤ d) :
    z.length ≤ d * h := by
  have sub := nd.length_le_of_subset covered
  rw [← count]
  apply Nat.le_trans sub
  clear sub covered count
  induction cs with
  | nil => simp
  | cons c t ih =>
    have a := short c (by simp)
    have b := ih (fun e u => short e (by simp [u]))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- A long circuit costs s-1 forced rows. Its quotient nullity
pays at least two, versus the one unit already in the circuit. -/
theorem localBill (s d m n : Nat) (long : d < s) (circuitRank : m + 1 = s)
    (cover : d*n + s ≤ d*s) :
    m ≤ (2*d-1) * (m-n) := by
  have pos : n < m := by
    apply Nat.lt_of_not_ge; intro ge
    have := Nat.mul_le_mul_left d ge
    rw [← circuitRank,Nat.mul_succ] at cover
    omega
  have p := Nat.mul_le_mul_left (d-1) (show 1 ≤ m-n by omega)
  rw [Nat.mul_one, Nat.sub_mul, Nat.one_mul] at p
  rw [← circuitRank,Nat.mul_succ] at cover
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_assoc, Nat.mul_assoc]
  rw [Nat.mul_sub] at p
  omega

/-- Online in prefix order. The endpoints Y include the whole
circuit. The next contraction only needs a basis of that circuit,
so the chain is required in closure rather than by set inclusion. -/
theorem scan (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (quot : ∀ Y y, Sp M Y y → Sp N Y y)
    (X Y : Nat → Mask α) (s : Nat → Nat) (d k : Nat)
    (inside : ∀ i < k, Sub (X i) (Y i))
    (next : ∀ i, i+1 < k →
      M.r (Y i) + N.r (X (i+1)) ≤ M.r (X (i+1)) + N.r (Y i))
    (long : ∀ i < k, d < s i)
    (ranks : ∀ i < k, M.r (Y i) + 1 = M.r (X i) + s i)
    (covered : ∀ i < k, d * N.r (Y i) + s i ≤ d * N.r (X i) + d * s i)
    (mono : ∀ A B, Sub A B → N.r A ≤ N.r B)
    (E : Mask α) (top : ∀ x, E x) :
    ((List.range k).map fun i => s i - 1).sum ≤ (2*d-1) * (M.r E - N.r E) := by
  let gap (A : Mask α) := M.r A - N.r A
  have order {A B : Mask α} (ab : Sub A B) : gap A ≤ gap B := by
    have := monotone M N xs full quot ab
    unfold gap; omega
  have aux (j : Nat) (le : j ≤ k) (Z : Mask α)
      (endp : ∀ i, i+1 = j → gap (Y i) ≤ gap Z) :
      ((List.range j).map fun i => s i - 1).sum ≤ (2*d-1) * gap Z := by
    induction j generalizing Z with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega) (X i) (by
        intro a eq
        have := next a (by omega)
        rw [← eq]; unfold gap; omega)
      have r := ranks i le
      have l := long i le
      have h := covered i le
      have b := mono _ _ (inside i le)
      have pay := localBill (s i) d (s i - 1) (N.r (Y i) - N.r (X i)) l
        (by omega) (by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left d b; omega)
      have bound : gap (X i) + (s i - 1 - (N.r (Y i) - N.r (X i))) ≤ gap Z := by
        have := endp i rfl
        have m := monotone M N xs full quot (inside i le)
        have low := monotone M N xs full quot (X := fun _ => False) (Y := X i)
          (fun _ u => u.elim)
        rw [M.zero,N.zero] at low
        unfold gap at *; omega
      have budget := Nat.mul_le_mul_left (2*d-1) bound
      rw [Nat.mul_add] at budget
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Nat.le_trans (Nat.add_le_add prev pay) budget
  exact aux k (Nat.le_refl _) E (fun _ _ => order fun y _ => top y)

end LinearMatroid.RowErasure
