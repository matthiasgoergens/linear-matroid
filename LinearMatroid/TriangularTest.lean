import LinearMatroid.AdjacentBudget

/-! Count differing exchanges by scanning two fundamental graphs at
the same basis. S holds the basis labels already released. -/
namespace LinearMatroid.TriangularTest
open Freeze DotLayers
variable {α : Type} {M : Rank α} {A B S T U : Mask α}

inductive Scan (M : Rank α) (A B U : Mask α) : Mask α → Nat → Prop
  | done {S : Mask α} : Scan M A B U S 0
  | step {S : Mask α} {x y : α} {n : Nat}
      (hx : U x) (hy : U y)
      (essential : M.r (join S A) < M.r (add x (join S A)))
      (after : M.r (add x (join (add y S) A)) ≤ M.r (join (add y S) A))
      (before : M.r (add x (join S B)) ≤ M.r (join S B))
      (next : Scan M A B U (add y S) n) : Scan M A B U S (n+1)

private theorem carry {U V : Mask α} (sub : Sub U V) (eq : M.r U = M.r V)
    (x : α) (xs : List α) (full : ∀ a, a ∈ xs) :
    M.r (add x U) = M.r (add x V) := by
  have le := M.diminish x U V sub
  exact Nat.le_antisymm (HiddenHierarchy.mono M xs full
    (fun z h => h.imp_right (sub z))) (by omega)

private theorem push (x : α) (S A : Mask α) : join (add x S) A = add x (join S A) := by
  funext z; simp only [join,add,or_assoc]

theorem bill (xs : List α) (full : ∀ a, a ∈ xs) {n : Nat}
    (scan : Scan M A B U S n) (sub : Sub S T) (tu : Sub T U)
    (eq : M.r (join S A) = M.r (join T A)) : n + gap M B U ≤ gap M B T := by
  induction scan generalizing T with
  | done => simpa using anti (M := M) xs full B tu
  | @step S x y n hx hy essential after before next ih =>
    have sa : Sub (join S A) (join T A) := fun z h => h.imp_left (sub z)
    have sb : Sub (join S B) (join T B) := fun z h => h.imp_left (sub z)
    have xe := carry sa eq x xs full
    have win : M.r T < M.r (add x T) :=
      Rank.smaller (B := join T A) (fun _ => Or.inl) (by omega)
    have lose := M.diminish x _ _ sb
    have dec : gap M B (add x T) < gap M B T := by
      unfold gap
      rw [push]
      have := HiddenHierarchy.mono M xs full (A := add x T) (B := add x (join T B))
        (fun z h => h.imp_right Or.inl)
      omega
    have ye := carry sa eq y xs full
    have no := M.diminish x (add y (join S A)) (add y (join T A))
      (fun z h => h.imp_right (sa z))
    rw [push] at after
    have eq' : M.r (join (add y S) A) = M.r (join (add y (add x T)) A) := by
      rw [push,push,push,show add y (add x (join T A)) = add x (add y (join T A)) by
        funext z; simp [add,or_left_comm]]
      have := M.step x (add y (join T A))
      omega
    have recBound := ih (T := add y (add x T)) (fun z h =>
      h.imp_right (fun u => Or.inr (sub z u))) (fun z h => by
        rcases h with rfl | rfl | h
        · exact hy
        · exact hx
        · exact tu z h) eq'
    have := anti (M := M) xs full B (A := add x T) (B := add y (add x T))
      (fun _ => Or.inr)
    omega

theorem bound (xs : List α) (full : ∀ a, a ∈ xs) {n : Nat}
    (scan : Scan M A B U S n) (su : Sub S U) :
    n + M.r S + M.r (join U B) ≤ M.r (join S B) + M.r U := by
  have h := bill xs full scan (T := S) (fun _ => id) su rfl
  have := HiddenHierarchy.mono M xs full (A := S) (B := join S B) (fun _ => Or.inl)
  unfold gap at h
  omega

end LinearMatroid.TriangularTest
