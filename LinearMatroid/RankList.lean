import LinearMatroid.SquareRepair

/-! Rank savings from a random contraction and all one-row releases.
A retains the rows B and sampled outsiders. S marks contractions. -/
namespace LinearMatroid.RankList
open Classical LocalOrder Repair
noncomputable section
variable {α : Type}

def frozen (B S : Mask α) : Mask α := fun x => B x ∧ S x

def release (M : Rank α) (B A S : Mask α) (x : α) (t : List α) :=
  B x ∧ pick M (fun y => frozen B S y ∧ y ≠ x) A x t

theorem own (M : Rank α) (B A S : Mask α) (x : α) (t : List α) :
    release M B A (add x S) x t = release M B A S x t := by
  have e : (fun y => frozen B (add x S) y ∧ y ≠ x) =
      (fun y => frozen B S y ∧ y ≠ x) := by
    funext y
    by_cases h : y = x <;> simp [frozen, add, h]
  simp only [release,e]

theorem lift (M : Rank α) (A C : Mask α) (x : α) (t : List α)
    (h : pick M C A x t) : takeItem M A x t :=
  ⟨h.1,Rank.smaller (fun _ e => Or.inr e) h.2⟩

def saved (M : Rank α) (B A S : Mask α) (x : α) (t : List α) :=
  S x ∧ release M B A S x t

theorem disjoint (M : Rank α) (B A S : Mask α) (x : α) (t : List α)
    (h : saved M B A S x t) :
    takeItem M A x t ∧ ¬ pick M (frozen B S) A x t := by
  refine ⟨lift M _ _ _ _ h.2.2, ?_⟩
  have mem : pool (frozen B S) A t x := Or.inl ⟨h.2.1,h.1⟩
  have eq : add x (pool (frozen B S) A t) = pool (frozen B S) A t := by
    funext y
    apply propext
    exact ⟨fun e => e.elim (fun a => a.symm ▸ mem) id,Or.inr⟩
  simp [pick,eq]

theorem poolCount (M : Rank α) (B A S : Mask α) (xs : List α) :
    tally (pick M (frozen B S) A) xs ≤
    tally (release M B A S) xs + errors M B A xs := by
  unfold errors
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have imp : pick M (frozen B S) A x t →
        release M B A S x t ∨ (¬ B x ∧ takeItem M A x t) := by
      intro h
      by_cases b : B x
      · exact .inl ⟨b,h.1,Rank.smaller (fun _ e => Or.imp_left And.left e) h.2⟩
      · exact .inr ⟨b,lift M _ _ _ _ h⟩
    simp only [tally]
    split <;> split <;> split <;> first | omega | grind

theorem savingLaw (M : Rank α) (B A : Mask α) (xs : List α)
    (nd : xs.Nodup) (full : ∀ y, y ∈ xs) (c : Nat) (ys : List α) :
    massD c xs (fun s => tally (release M B A s) ys) =
      (c+1) * massD c xs (fun s => tally (saved M B A s) ys) := by
  induction ys with
  | nil =>
    have h := plus c xs (fun _ => 0) (fun _ => 0)
    simp only [Nat.add_zero] at h
    have z : massD c xs (fun _ => 0) = 0 := by omega
    simp [tally,z]
  | cons x t ih =>
    let f := fun s => if release M B A s x t then 1 else 0
    have e := coin c xs nd x (full x) f (fun s => by simp only [f,own])
    have u : (fun s => if s x then f s else 0) =
        (fun s => @ite Nat (saved M B A s x t) (propDecidable _) 1 0) := by
      funext s; by_cases v : s x <;> simp [v,f,saved]
    rw [u] at e
    simp only [tally,plus,ih,Nat.mul_add (c+1)]
    exact congrArg (· + _) e

/-- Quantities may be scaled to clear a common probability denominator. -/
theorem rankBudget (r first second hits savedCount d : Nat)
    (overlap : 2*r ≤ d*hits)
    (firstMean : r + d*first = d*r)
    (poolBound : first + hits ≤ d*savedCount + r)
    (fixed : first+second+savedCount = r) :
    d*d*(first+second) + r ≤ d*d*r := by
  have h := Nat.mul_le_mul_left d poolBound
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc] at h
  have z := congrArg (fun a => d*d*a) fixed
  simp only [Nat.mul_add] at z ⊢
  omega

/-- The sampled rank s may fall below r. Missing rank and list
hits on the sampled answer give the same credit. -/
theorem sampledBudget (r s first second k z d : Nat)
    (pos : 2 ≤ d) (sub : s ≤ r)
    (coverage : 2*r + d*k ≤ d*r)
    (mean : s + d*first = d*s)
    (pool : first ≤ d*z + k) (fixed : first+second+z = s) :
    d*d*(first+second) + r ≤ d*d*r := by
  have h := Nat.mul_le_mul_left d pool
  rw [Nat.mul_add,← Nat.mul_assoc] at h
  have eq := congrArg (fun a => d*d*a) fixed
  simp only [Nat.mul_add] at eq ⊢
  have grow := Nat.mul_le_mul_right (r-s) (show d ≤ d*d by
    exact Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.mul_sub,Nat.mul_sub] at grow
  have m := Nat.mul_le_mul_left d sub
  have ms := Nat.mul_le_mul_left d m
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at ms
  omega

/-- Sum a finite prefix of the generation bills. D = d squared.
The rank overhead permits four parent ranks of extra keys per layer. -/
theorem generations (D r n sumR sumN : Nat)
    (rankFlow : D * sumR ≤ D*r + (D-1)*sumR)
    (keys : 2*sumN ≤ 2*n + sumN + 4*sumR) (pos : 1 ≤ D) :
    sumR ≤ D*r ∧ sumN ≤ 2*n + 4*(D*r) := by
  have e : (D-1)*sumR + sumR = D*sumR := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  omega

end
end LinearMatroid.RankList
