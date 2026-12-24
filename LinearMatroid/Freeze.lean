import LinearMatroid.LocalOrder

/-! Four complementary freezes. P is the cheap part of a basis.
C,D split its expensive part, X,Y split the cheap outsiders.
gain is the number of extra cheap labels after optimising a face. -/
namespace LinearMatroid.Freeze
open Classical LocalOrder
noncomputable section
variable {α : Type}
def join (A B : Mask α) : Mask α := fun x => A x ∨ B x

theorem marginal (M : Rank α) {A B : Mask α} (h : Sub A B)
    (X : Mask α) (xs : List α) :
    tally (pick M B X) xs ≤ tally (pick M A X) xs := by
  induction xs with
  | nil => simp [tally]
  | cons x t ih =>
    have imp : pick M B X x t → pick M A X x t := by
      intro p
      exact ⟨p.1, Rank.smaller (fun y u => Or.imp (h y) id u) p.2⟩
    simp only [tally]
    by_cases a : pick M B X x t
    · simp [a,imp a,ih]
    · simp [a]; omega

theorem dr (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {A B : Mask α} (h : Sub A B) (X : Mask α) :
    M.r (join B X) + M.r A ≤ M.r (join A X) + M.r B := by
  have eq (U : Mask α) : pool U X xs = join U X := by
    funext x; simp [pool,join,seen,full]
  have a := total M A X xs
  have b := total M B X xs
  rw [eq] at a b
  have := marginal M h X xs
  omega

def gain (M : Rank α) (P C X : Mask α) :=
  M.r (join (join P C) X) - M.r (join P C)

/-- At a threshold H is the frozen cheap part, L the free cheap
basis labels. Tally the minor greedy scan restricted to cheap free items.
The cardinality inputs are rank identities on subsets of the old basis. -/
theorem count (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (H L C X : Mask α) (old fixed : Nat)
    (indep : M.r (join H C) + old = M.r (join (join H L) C) + fixed) :
    fixed + tally (pick M (join H C) (join L X)) xs =
      old + gain M (join H L) C X := by
  have h := total M (join H C) (join L X) xs
  have eq : pool (join H C) (join L X) xs = join (join (join H L) C) X := by
    funext x; simp [pool,join,seen,full,or_left_comm,or_comm]
  rw [eq] at h
  have larger := total M (join (join H L) C) X xs
  rw [show pool (join (join H L) C) X xs = join (join (join H L) C) X by
      funext x; simp [pool,join,seen,full]] at larger
  unfold gain
  omega

theorem split (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P C X Y : Mask α) :
    M.r (join (join P C) (join X Y)) ≤
    M.r (join P C) + gain M P C X + gain M P C Y := by
  have h := dr M xs full (A := join P C) (B := join (join P C) X)
    (fun _ a => Or.inl a) Y
  rw [show join (join (join P C) X) Y = join (join P C) (join X Y) by
    funext x; simp [join,or_assoc]] at h
  unfold gain
  omega

theorem four (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (P C D X Y : Mask α)
    (basis : M.r (join P C) + M.r (join P D) =
      M.r P + M.r (join (join (join P (join X Y)) C) D)) :
    M.r (join P (join X Y)) - M.r P ≤
    gain M P C X + gain M P C Y + gain M P D X + gain M P D Y := by
  have h := dr M xs full (A := join P (join X Y))
    (B := join (join P (join X Y)) C) (fun _ a => Or.inl a) D
  have eq (U : Mask α) : join (join P (join X Y)) U =
      join (join P U) (join X Y) := by
    funext x; simp [join,or_left_comm,or_comm]
  rw [eq C,eq D] at h
  rw [eq C] at basis
  have := split M xs full P C X Y
  have := split M xs full P D X Y
  omega

end
end LinearMatroid.Freeze
