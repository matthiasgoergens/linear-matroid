import LinearMatroid.HiddenFrame

/-! Independent sampling of occurrences, followed by matroid closure. -/
namespace LinearMatroid.FlatScreen
open HiddenFrame Classical
noncomputable section
variable {α : Type}

def missed (M : Rank α) (S : Mask α) : List α → Nat
  | [] => 0
  | x :: xs => (if Sp M S x then 0 else 1) + missed M S xs

theorem anti (M : Rank α) {S T : Mask α} (h : Sub S T) (ys : List α) :
    missed M T ys ≤ missed M S ys := by
  induction ys with
  | nil => simp [missed]
  | cons y ys ih =>
    have := fun p : Sp M S y => up p h
    simp only [missed]
    grind

/-- Sum final misses on ys over (q+1)^|xs| tapes. Each occurrence
in xs gets one head (add to S) and q tails. -/
def total (q : Nat) (M : Rank α) (S : Mask α) (ys : List α) : List α → Nat
  | [] => missed M S ys
  | x :: xs => total q M (add x S) ys xs + q * total q M S ys xs

theorem bound (q : Nat) (M : Rank α) (H : Mask α)
    (cap : ∀ T, Sub T H → M.r T ≤ M.r H)
    (xs ys : List α) (S : Mask α) (sub : Sub S H) (inside : ∀ x ∈ xs, H x) :
    total q M S (xs.reverse ++ ys) xs ≤ (missed M S ys + q * (M.r H - M.r S)) * (q+1)^xs.length := by
  induction xs generalizing S ys with
  | nil => simp [total]
  | cons x xs ih =>
    have inc : Sub S (add x S) := fun _ h => Or.inr h
    have ext : Sub (add x S) H := by
      have := inside x (by simp)
      unfold Sub add at *
      grind
    have rest : ∀ z ∈ xs, H z := fun z hz => inside z (by simp [hz])
    have a := ih (x :: ys) (add x S) ext rest
    have b := Nat.mul_le_mul_left q (ih (x :: ys) S sub rest)
    have c := anti M inc ys
    have d := M.step x S
    have e := cap _ ext
    have hx : Sp M (add x S) x := by
      unfold Sp
      rw [show add x (add x S) = add x S by funext z; simp [add]]
      exact Nat.le_refl _
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,
      total,List.length_cons,Nat.pow_succ]
    simp only [missed,ite_eq_left hx] at a b
    apply Nat.le_trans (Nat.add_le_add a b)
    have cm := Nat.mul_le_mul_right ((q+1)^xs.length) c
    by_cases h : Sp M S x
    · have eq : M.r (add x S) = M.r S := Nat.le_antisymm h d.1
      rw [ite_eq_left h,eq]
      grind
    · have eq : M.r H - M.r S = M.r H - M.r (add x S) + 1 := by
        unfold Sp at h
        omega
      rw [ite_eq_right h,eq]
      grind

theorem sample (q : Nat) (M : Rank α) (H : Mask α)
    (cap : ∀ T, Sub T H → M.r T ≤ M.r H)
    (xs : List α) (inside : ∀ x ∈ xs, H x) :
    total q M (fun _ => False) xs.reverse xs ≤ q * M.r H * (q+1)^xs.length := by
  simpa [missed,M.zero] using bound q M H cap xs [] (fun _ => False)
    (fun _ h => False.elim h) inside

end
end LinearMatroid.FlatScreen
