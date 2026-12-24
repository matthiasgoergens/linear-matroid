import LinearMatroid.DuelSample

/-! A prefix certificate for arbitrary sets of cheap outsiders and expensive
insiders. Lists are most expensive first. -/
namespace LinearMatroid.DuelRace
open Classical LocalOrder LocalList Freeze Repair
noncomputable section
variable {α : Type}

theorem certificate (M : Rank α) (B E S : Mask α)
    (outside : ∀ x, S x → ¬ B x)
    (xs high low : List α) (full : ∀ x, x ∈ xs)
    (order : keep (join E S) xs = high ++ low)
    (cheap : ∀ x, x ∈ low ↔ S x) :
    let U : Mask α := fun x => B x ∧ ¬ E x
    M.r (join U S) ≤ M.r U + errors M B allItems xs := by
  let U : Mask α := fun x => B x ∧ ¬ E x
  let A := join E S
  have eq : (fun z => B z ∧ ¬ A z) = U := by
    funext z; simp [U,A,join]; grind
  have h := bound M B A xs full
  rw [only_local,order] at h
  have part : penalty M B A low ≤ penalty M B A (high ++ low) := by
    clear h order
    induction high with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      unfold penalty at *
      rw [List.cons_append,tally]
      omega
  have same (ys : List α) (sub : ∀ x ∈ ys, S x) :
      penalty M B A ys = tally (pick M U A) ys := by
    unfold penalty
    rw [eq]
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have n := outside x (sub x (by simp))
      have p := ih (fun y hy => sub y (by simp [hy]))
      simp only [tally,n,not_false_eq_true,true_and,p]
  have base := total M U A low
  have poolEq : pool U A low = join U S := by
    funext y; simp [pool,seen,cheap,A,join]; grind
  rw [poolEq] at base
  rw [same low (fun x hx => (cheap x).mp hx)] at part
  change M.r (join U S) ≤ M.r U + errors M B allItems xs
  omega


/-- A uniform decision process on d outcomes with a natural-valued
remaining target. Each active step has at least p improving outcomes.
The remaining target can never increase, even after success. -/
structure Race (σ : Type) (d p : Nat) where
  next : σ → Nat → σ
  left : σ → Nat
  drift : ∀ x, 0 < left x →
    ((List.range d).map (fun i => left (next x i))).sum + p ≤ d * left x
  done : ∀ x, left x = 0 → ∀ i, left (next x i) = 0

variable {σ : Type} {d p : Nat}

/-- Number of length-n draw strings leaving the target unfinished. -/
def bad (R : Race σ d p) : Nat → σ → Nat
  | 0, x => if R.left x = 0 then 0 else 1
  | n+1, x => ((List.range d).map (fun i => bad R n (R.next x i))).sum

theorem count (R : Race σ d p) (x : σ) (n : Nat) :
    bad R n x * (n*p) ≤ d^n * (d * R.left x) ∧ bad R n x ≤ d^n := by
  induction n generalizing x with
  | zero => simp [bad]; split <;> omega
  | succ n ih =>
    have sum (l : List Nat) :
        let b := (l.map (fun i => bad R n (R.next x i))).sum
        b * (n*p) ≤ d^n * (d * (l.map (fun i => R.left (R.next x i))).sum) ∧
          b ≤ d^n * l.length := by
      induction l with
      | nil => simp
      | cons i t ht =>
        have := ih (R.next x i)
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,
          Nat.mul_add,Nat.mul_one] at ht ⊢
        omega
    have h := sum (List.range d)
    simp only [List.length_range] at h
    rw [bad,Nat.pow_succ,Nat.succ_mul,Nat.mul_add,Nat.mul_assoc (d^n) d]
    refine ⟨?_,h.2⟩
    by_cases z : R.left x = 0
    · have zero (l : List Nat) :
          (l.map (fun i => bad R n (R.next x i))).sum = 0 := by
        induction l with
        | nil => rfl
        | cons i l hl =>
          have stop (m : Nat) (y : σ) (e : R.left y = 0) : bad R m y = 0 := by
            induction m generalizing y with
            | zero => simp [bad,e]
            | succ m hm =>
              rw [bad]
              have aux (a : List Nat) : (a.map (fun j => bad R m (R.next y j))).sum = 0 := by
                induction a with
                | nil => rfl
                | cons j a ha => simp [ha,hm _ (R.done y e j)]
              exact aux _
          simp [hl,stop n _ (R.done x z i)]
      rw [zero]; simp
    have dr := Nat.mul_le_mul_left (d^n) (Nat.mul_le_mul_left d (R.drift x (by omega)))
    rw [Nat.mul_add,Nat.mul_add] at dr
    have extra := Nat.mul_le_mul_right p h.2
    rw [Nat.mul_assoc] at extra
    omega

end
end LinearMatroid.DuelRace
