import LinearMatroid.ChainClaims

/-! A distribution of true countertests can replace a bounded opposite claim.
Lists represent rational probability measures by uniform sampling with repetition. -/
namespace LinearMatroid.FractionalClaims
open Classical ChainClaims
noncomputable section
variable {A B : Type}

theorem transpose (xs : List A) (ys : List B) (hit : A → B → Prop) :
    (xs.map fun x => count ys (hit x)).sum =
      (ys.map fun y => count xs (fun x => hit x y)).sum := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys h => simp [count] at h ⊢; exact h
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp [count]
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons]
      unfold count at *
      by_cases h : hit x y <;> simp [h] at * <;> omega

theorem average (xs : List A) (ys : List B) (hit : A → B → Prop)
    (k : Nat) (pos : 0 < ys.length)
    (lo : xs.length * ys.length ≤ k * (xs.map fun x => count ys (hit x)).sum) :
    ∃ y ∈ ys, xs.length ≤ k * count xs (fun x => hit x y) := by
  rw [transpose xs ys hit, Nat.mul_comm xs.length] at lo
  apply Classical.byContradiction
  intro bad
  have hi (l : List B) (sub : l ⊆ ys) :
      k * (l.map fun y => count xs (fun x => hit x y)).sum + l.length ≤
        l.length * xs.length := by
    induction l with
    | nil => simp
    | cons y l ih =>
      have := ih (fun z m => sub (.tail _ m))
      have b : ¬ xs.length ≤ k * count xs (fun x => hit x y) :=
        fun h => bad ⟨y,sub (.head _),h⟩
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
      omega
  have := hi ys (fun _ m => m)
  omega


/-- Every claim of length d meets a 1/k fraction of the countertests.
Choose a countertest hitting a 1/(dk) fraction of all endpoints. -/
theorem fractional (rows : List (List A)) (ys : List B) (hit : A → B → Prop)
    (k d : Nat) (pos : 0 < ys.length)
    (short : ∀ row ∈ rows, row.length ≤ d)
    (each : ∀ row ∈ rows, ys.length ≤ k * count ys (fun y => ∃ x ∈ row, hit x y)) :
    ∃ y ∈ ys, rows.flatten.length ≤ d*k * count rows.flatten (fun x => hit x y) := by
  apply average rows.flatten ys hit (d*k) pos
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have tail := ih (fun r m => short r (.tail _ m)) (fun r m => each r (.tail _ m))
    have h := each row (.head _)
    have union (l : List A) :
        count ys (fun y => ∃ x ∈ l, hit x y) ≤ (l.map fun x => count ys (hit x)).sum := by
      induction l with
      | nil => simp [count]
      | cons x l u =>
        rw [List.map_cons,List.sum_cons]
        exact Nat.le_trans (mono ys (fun y _ h => by simpa using h))
          (Nat.le_trans (join ys (hit x) (fun y => ∃ z ∈ l, hit z y)) (Nat.add_le_add_left u _))
    have head := Nat.mul_le_mul (short row (.head _))
      (Nat.le_trans h (Nat.mul_le_mul_left k (union row)))
    rw [← Nat.mul_assoc] at head
    simp only [List.flatten_cons,List.length_append,List.map_append,List.sum_append,
      Nat.add_mul,Nat.mul_add]
    exact Nat.add_le_add head tail

theorem score (covered skipped bad w errors : Nat)
    (coverage : covered ≤ w + skipped) (precision : errors ≤ bad) :
    covered + 96*errors ≤ w + skipped + 96*bad := by omega

end
end LinearMatroid.FractionalClaims

namespace LinearMatroid.FractionalClaims

/-- Conditional winner coverage a, conditional fractional blocking c.
s is the unconditional probability of skipping a covered win.
tp and fp are unconditional true and false positive probabilities. -/
theorem advantage (p a c s tp fp : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (miss : p*a ≤ tp+s) (bad : fp ≤ (1-p)*(1-c)) (hs : 0 ≤ s) :
    p*(1-p)*(a+c-1) ≤ tp - p*(tp+fp) + s := by
  have := Rat.mul_le_mul_of_nonneg_left miss (show 0 ≤ 1-p by grind)
  have := Rat.mul_le_mul_of_nonneg_left bad lo
  have := Rat.mul_nonneg lo hs
  grind

end LinearMatroid.FractionalClaims
