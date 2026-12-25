import LinearMatroid.SquareRepair

/-! A filter for adding a whole set X of outsider occurrences at once.
They may be interleaved with the retained rows, even within a tie. -/
namespace LinearMatroid.LabelSquare
open Classical Freeze LocalOrder
noncomputable section
variable {α : Type}

def hits (M : Rank α) (A X : Mask α) (xs : List α) :=
  tally (fun y t => X y ∧ M.r (seen A t) < M.r (add y (seen A t))) xs

/-- A block has a winner iff some member beats the old prefix alone.
Zero hits implies unchanged prefix rank. -/
theorem hit (M : Rank α) (A X : Mask α) (xs : List α) :
    (hits M (join A X) X xs = 0 ↔ hits M A X xs = 0) ∧
    (hits M A X xs = 0 → M.r (seen (join A X) xs) = M.r (seen A xs)) := by
  induction xs with
  | nil =>
    have eq (S : Mask α) : seen S [] = fun _ => False := by funext x; simp [seen]
    simp [hits,tally,eq]
  | cons y t ih =>
    by_cases h : hits M A X t = 0
    · have eq := ih.2 h
      have sub : Sub (seen A t) (seen (join A X) t) :=
        fun _ p => ⟨p.1,.inl p.2⟩
      have ext : M.r (add y (seen (join A X) t)) = M.r (add y (seen A t)) := by
        have up := M.diminish y _ _ sub
        have lower := total M (add y (seen A t)) (join A X) t
        have e : pool (add y (seen A t)) (join A X) t = add y (seen (join A X) t) := by
          funext z; apply propext
          exact ⟨fun w => w.elim (fun u => u.imp_right (sub z)) Or.inr,
            fun w => w.elim (fun p => .inl (.inl p)) Or.inr⟩
        rw [e] at lower
        omega
      have pos (S : Mask α) (m : S y) : seen S (y::t) = add y (seen S t) := by
        funext z; simp only [seen,List.mem_cons,add]; grind
      have neg (S : Mask α) (m : ¬ S y) : seen S (y::t) = seen S t := by
        funext z; simp only [seen,List.mem_cons]; grind
      have g := ih.1.mpr h
      unfold hits at *
      simp only [tally,h,g,ext,eq,Nat.add_zero]
      refine ⟨by split <;> simp_all,?_⟩
      intro miss
      by_cases ay : A y
      · rw [pos A ay,pos _ (Or.inl ay : join A X y),ext]
      rw [neg A ay]
      by_cases xy : X y
      · rw [pos _ (Or.inr xy : join A X y),ext]
        have := M.step y (seen A t)
        simp [xy] at miss; omega
      · rw [neg _ (show ¬ join A X y by simp [join,ay,xy]),eq]
    · have g := mt ih.1.mp h
      unfold hits at *
      simp only [tally]
      omega

/-- All amounts are scaled expectations. S counts released row
occurrences, T sampled outsider keys, U and V the two pairs of
survivor counts. Rank is charged in addition to distinct keys. -/
theorem budget (n r s t u v k child : Nat)
    (rows : 8*s ≤ r) (keys : 8*t ≤ n)
    (out : u ≤ 16*k) (inside : v ≤ 16*k)
    (bill : child ≤ 2*t + u + 4*s + 2*v + 2*k)
    (quality : 200*k ≤ r) : 4*child ≤ 3*(n+r) := by omega


/-- The same recursion allows any fixed integer surcharge on rank.
In particular all trials may share a single batch of extrema. -/
theorem weightedBudget (n r s t u v k keys rank extra : Nat)
    (rows : 8*s ≤ r) (sample : 8*t ≤ n)
    (out : u ≤ 16*k) (inside : v ≤ 16*k)
    (keyBill : keys ≤ 2*t + u + 2*s + v)
    (rankBill : rank ≤ 2*s + v)
    (quality : 200*k ≤ r) :
    4*(keys + (1+extra)*rank) ≤ 3*(n + (1+extra)*r) := by
  have base : 4*(keys+rank) ≤ 3*(n+r) := by omega
  have small : 4*rank ≤ 3*r := by omega
  have more := Nat.mul_le_mul_left extra small
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
  simp only [Nat.mul_left_comm extra] at more
  omega

/-- In a quota subtree, the number of bins touched by the cheap
prefix is bounded by twice its greedy rank. -/
theorem occupied (c rankSum occupiedInputs occupiedOutputs : Nat)
    (input : occupiedInputs ≤ 2*rankSum)
    (map : occupiedOutputs ≤ occupiedInputs)
    (slots : occupiedOutputs ≤ 2*c) :
    occupiedOutputs ≤ 2 * min c rankSum := by omega

/-- With 2c bins, the probability of avoiding a fixed bin through
at most c independent throws is at least 1/2. -/
theorem avoid (c m : Nat) (small : m ≤ c) :
    (2*c)^m ≤ 2*(2*c-1)^m := by
  by_cases z : c = 0
  · have : m = 0 := by omega
    subst m; simp
  have bern (j : Nat) (h : j ≤ c) :
      (2*c-j)*(2*c)^j ≤ 2*c*(2*c-1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := Nat.mul_le_mul_right (2*c-1) (ih (by omega))
      have b : (2*c-(j+1))*(2*c) ≤ (2*c-j)*(2*c-1) := by
        have e : 2*c-(j+1)+1 = 2*c-j := by omega
        have f : 2*c-1+1 = 2*c := by omega
        have g : 2*c-(j+1) ≤ 2*c-1 := by omega
        conv => lhs; arg 2; rw [← f]
        conv => rhs; arg 1; rw [← e]
        grind
      have d := Nat.mul_le_mul_right ((2*c)^j) b
      simp only [Nat.pow_succ]
      grind
  have t := Nat.mul_le_mul_right ((2*c)^m) (show c ≤ 2*c-m by omega)
  have e := Nat.le_trans t (bern m small)
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    using e : c*(2*c)^m ≤ c*(2*(2*c-1)^m)) (by omega)

/-- Avoiding earlier inputs in two groups gives the 1/4 factor. -/
theorem route (c m : Nat) (small : m ≤ 2*c) :
    (2*c)^m ≤ 4*(2*c-1)^m := by
  let a := min m c
  have am : a ≤ m := by unfold a; omega
  have eq : m = a + (m-a) := by omega
  have h := Nat.mul_le_mul (avoid c a (by unfold a; omega))
    (avoid c (m-a) (by unfold a; omega))
  conv => lhs; rw [eq,Nat.pow_add]
  conv => rhs; arg 2; rw [eq,Nat.pow_add]
  grind

end
end LinearMatroid.LabelSquare
