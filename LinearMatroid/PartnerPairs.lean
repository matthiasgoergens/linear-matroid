import LinearMatroid.ScoreWindows

/-! Rank loss on delaying pairs, and the integrated budget in PARTNER_PAIRS.md. -/
namespace LinearMatroid.PartnerPairs
open Classical LocalOrder
variable {α : Type}

/-- Every good removed label is a coloop at the original prefix.
They can all be charged at once, even in an arbitrary reinsertion order. -/
theorem reinsert (M : Rank α) (A R good : Mask α) (xs : List α)
    (unique : xs.Nodup) (sub : Sub A R)
    (outside : ∀ x ∈ xs, R x ∧ ¬ A x)
    (live : ∀ x ∈ xs, good x → M.r (fun y => R y ∧ y ≠ x) < M.r R) :
    M.r A + sizeOfMask good xs ≤ M.r (pool A (fun _ => True) xs) := by
  induction xs with
  | nil =>
    rw [show pool A (fun _ => True) [] = A by funext y; simp [pool,seen]]
    exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp unique
    have rest := ih nd (fun y h => outside y (by simp [h]))
      (fun y h => live y (by simp [h]))
    let P := pool A (fun _ => True) xs
    have one : pool A (fun _ => True) (x::xs) = add x P := by
      funext y; simp [P,pool,seen,add,or_left_comm]
    rw [one]
    change M.r A + sizeOfMask good xs ≤ M.r P at rest
    change M.r A + ((if good x then 1 else 0) + sizeOfMask good xs) ≤ _
    obtain ⟨rx,ax⟩ := outside x (by simp)
    split
    · next g =>
      have le : Sub P (fun y => R y ∧ y ≠ x) := by
        rintro y (a|⟨m,_⟩)
        · exact ⟨sub y a, fun e => ax (e ▸ a)⟩
        · exact ⟨(outside y (by simp [m])).1, fun e => fresh (e ▸ m)⟩
      have h := live x (by simp) g
      have eq : add x (fun y => R y ∧ y ≠ x) = R := by
        funext y; by_cases e : y = x
        · simp [e,add,rx]
        · simp [add,e]
      have step := Rank.smaller (M := M) (x := x) le (by rw [eq]; exact h)
      omega
    · have := M.step x P
      omega

theorem delay (M : Rank α) (A R good : Mask α) (xs : List α)
    (unique : xs.Nodup) (sub : Sub A R)
    (diff : ∀ x, x ∈ xs ↔ R x ∧ ¬ A x)
    (live : ∀ x ∈ xs, good x → M.r (fun y => R y ∧ y ≠ x) < M.r R)
    (kept removed bad : Nat) (fills : kept + removed = M.r R)
    (count : removed ≤ sizeOfMask good xs + bad) :
    M.r A ≤ kept + bad := by
  have h := reinsert M A R good xs unique sub (fun x => (diff x).mp) live
  have eq : pool A (fun _ => True) xs = R := by
    funext y
    simp only [pool,seen,diff,and_true]
    have := sub y
    grind
  rw [eq] at h
  omega

/-- A realised centred count contribution for a block of two.
Subtracting the constant one is valid after centring the time. -/
theorem centred (t mean : Rat) (k : Nat) (small : k ≤ 2)
    (width : mean-1 ≤ t ∧ t ≤ mean+1) :
    (mean-t)*((k : Rat)-1) ≤ if k = 1 then 0 else 1 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with h|h|h <;> subst k <;> simp <;> grind

theorem bill (q overlap bad covariance : Rat)
    (ok : q ≤ overlap) (loss : bad ≤ 2-overlap-q)
    (cov : covariance ≤ 1-q) : bad + covariance ≤ 3*(1-q) := by grind

theorem grid (deficit singles integral averaged errors : Rat)
    (bound : integral ≤ singles/8 + 3*deficit)
    (jensen : averaged ≤ integral)
    (window : errors/4 ≤ 12*averaged) :
    errors ≤ 6*singles + 144*deficit := by grind

theorem replaceConstant (a b deficit actual : Rat)
    (first : 1/2 - 2*deficit ≤ a) (second : 1/2 - 2*deficit ≤ b)
    (cap : actual ≤ 2) : actual ≤ 2*(a+b) + 8*deficit := by grind

/-- A bit predicted after the comparison. Its prior Bernoulli variance
is its mean posterior variance plus the squared movement of its mean. -/
theorem reveal (p deficit err movement residual : Rat)
    (near : -2*deficit ≤ p-1/2 ∧ p-1/2 ≤ 2*deficit)
    (range : 0 ≤ p ∧ p ≤ 1)
    (variance : p*(1-p) = movement + residual)
    (guess : residual ≤ err) : 1/4 ≤ movement + err + deficit := by
  by_cases h : 1/2 ≤ p
  · have := Rat.mul_nonneg (show 0 ≤ p-1/2 by grind) (show 0 ≤ 1-p by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1/2-p by grind) range.1
    grind

end LinearMatroid.PartnerPairs
