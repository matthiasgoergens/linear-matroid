import LinearMatroid.FractionalClaims
import LinearMatroid.Cover

/-! Certified batches on the difference between two bases. -/
namespace LinearMatroid.ChangedPivots
open Classical ChainClaims
noncomputable section
variable {α β : Type}

def joinList (A : Mask α) (s : List α) : Mask α := fun x => A x ∨ x ∈ s

theorem noGain (M : Rank α) (A : Mask α) (s : List α)
    (h : ∀ z ∈ s, M.r (add z A) ≤ M.r A) :
    M.r (joinList A s) = M.r A := by
  induction s with
  | nil => rw [show joinList A [] = A by funext x; simp [joinList]]
  | cons z s ih =>
    have e : joinList A (z::s) = add z (joinList A s) := by
      funext x; simp [joinList,add]; grind
    rw [e]
    have := M.diminish z A (joinList A s) (fun _ a => .inl a)
    have := M.step z (joinList A s)
    have := h z (by simp)
    have := ih (fun w a => h w (by simp [a]))
    omega

/-- A list spanning v over the contracted set C must hit every
fundamental row A (the basis minus that row) hit by v. -/
theorem spanHit (M : Rank α) (C A : Mask α) (s : List α) (v : α)
    (sub : Sub C A) (span : M.r (add v (joinList C s)) ≤ M.r (joinList C s))
    (hit : M.r A < M.r (add v A)) :
    ∃ z ∈ s, M.r A < M.r (add z A) := by
  apply Classical.byContradiction
  intro neg
  have bad : ∀ z ∈ s, M.r (add z A) ≤ M.r A :=
    fun z hz => Nat.le_of_not_gt (fun h => neg ⟨z,hz,h⟩)
  have h := noGain M A s bad
  have h' := noGain M (add v A) s (by
    intro z hz
    have := M.diminish z A (add v A) (fun _ a => .inr a)
    have := bad z hz
    omega)
  have e : joinList (add v A) s = add v (joinList A s) := by
    funext x; simp [joinList,add,or_assoc]
  rw [e] at h'
  have := M.diminish v (joinList C s) (joinList A s)
    (fun x a => Or.imp (sub x) id a)
  omega

theorem cover (xs : List α) (ys : List β) (E : α → β → Prop) (d : Nat)
    (hit : ∀ x ∈ xs, ∃ y ∈ ys, E x y)
    (cap : ∀ y ∈ ys, count xs (fun x => E x y) ≤ d) :
    xs.length ≤ ys.length * d := by
  refine Nat.le_trans (show xs.length ≤ (xs.map fun x => count ys (E x)).sum from ?_) ?_
  · clear cap
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨y,hy,h⟩ := hit x (by simp)
      have pos : 0 < count ys (E x) := List.length_pos_of_mem
        (show y ∈ ys.filter (fun z => decide (E x z)) by simp [hy,h])
      have := ih (fun z hz => hit z (by simp [hz]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  · rw [FractionalClaims.transpose]
    clear hit
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have := ih (fun z hz => cap z (by simp [hz]))
      have := cap y (by simp)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem progress (Y : List β) (U : List α) (S : List β)
    (E : α → β → Prop) (a b : Nat)
    (nom : ∀ y ∈ Y, ∃ u ∈ U, E u y)
    (span : ∀ u ∈ U, ∃ z ∈ S, E u z)
    (row : ∀ u ∈ U, count Y (E u) ≤ a)
    (col : ∀ z ∈ S, count U (fun u => E u z) ≤ b) :
    Y.length ≤ S.length * b * a :=
  Nat.le_trans (cover Y U (fun y u => E u y) a nom row)
    (Nat.mul_le_mul_right a (cover U S E b span col))

def two (E : α → β → Prop) :=
  ∀ x i j k, E x i → E x j → E x k → i = j ∨ i = k ∨ j = k

/-- Deleting the pivot endpoints and filling only across their
neighbourhoods preserves the two degree bounds. Apply also transposed. -/
theorem preserve (E F : α → β → Prop) (x : α) (y : β)
    (row : two E) (edge : E x y)
    (fill : ∀ u v, F u v → u ≠ x ∧ v ≠ y ∧ (E u v ∨ E u y ∧ E x v)) :
    two F := by
  intro u i j k hi hj hk
  have a := fill u i hi
  have b := fill u j hj
  have c := fill u k hk
  unfold two at row
  grind

theorem geometric (k : Nat → Nat) (step : ∀ i, 4 * k (i+1) ≤ 3 * k i)
    (t : Nat) : 4^t * k t ≤ 3^t * k 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc, Nat.mul_comm (3^t), Nat.mul_assoc 3]
    exact Nat.le_trans (Nat.mul_le_mul_left (4^t) (step t)) (by
      rw [← Nat.mul_assoc, Nat.mul_comm (4^t), Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 ih)
end
end LinearMatroid.ChangedPivots
