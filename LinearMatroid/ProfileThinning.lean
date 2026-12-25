import LinearMatroid.Freeze

/-! Keep the unselected rows R. A greedy scan over R changes the
partner of a surviving losing row only towards that row. -/
namespace LinearMatroid.ProfileThinning
open Classical Freeze
noncomputable section
variable {α : Type}

/-- Scan a list from the cheap end, after an initial set A.
Add the selected elements to a second mask D. -/
def extend (M : Rank α) (A D : Mask α) : List α → Mask α
  | [] => D
  | x :: t =>
    let V := extend M A D t
    if M.r (join A (fun y => y ∈ t)) < M.r (add x (join A (fun y => y ∈ t)))
    then add x V else V

theorem contained (M : Rank α) (A D : Mask α) (xs : List α) :
    Sub (extend M A D xs) (join D (fun y => y ∈ xs)) := by
  induction xs with
  | nil => exact fun _ h => .inl h
  | cons x t ih =>
    intro y h
    simp only [extend] at h
    have step : extend M A D t y → D y ∨ y ∈ x::t :=
      fun v => (ih y v).imp_right (List.mem_cons_of_mem x)
    split at h
    · exact h.elim (fun e => .inr (List.mem_cons.mpr (.inl e))) step
    · exact step h

/-- If b raises rank over a smaller set at the cut, all later
accepted elements remain independent even in the presence of b. -/
theorem preserve (M : Rank α) (A D : Mask α) (b : α)
    (sub : Sub (add b D) A) (inc : M.r D < M.r (add b D)) (xs : List α) :
    M.r (extend M A D xs) < M.r (add b (extend M A D xs)) := by
  induction xs with
  | nil => exact inc
  | cons x t ih =>
    simp only [extend]
    split
    · rename_i jump
      have small : Sub (add b (extend M A D t)) (join A (fun y => y ∈ t)) := by
        intro y h
        rcases h with e|v
        · exact .inl (sub y (.inl e))
        · exact (contained M A D t y v).imp_left (fun d => sub y (.inr d))
      have := Rank.smaller small jump
      have := M.step x (extend M A D t)
      rw [show add b (add x (extend M A D t)) = add x (add b (extend M A D t)) by
        funext y; simp [add, or_left_comm]]
      omega
    · exact ih

/-- The scan on an expensive suffix starts over the full cheap
prefix, even if only its jumps were retained. -/
theorem append (M : Rank α) (A D : Mask α) (hi lo : List α) :
    extend M A D (hi ++ lo) =
      extend M (join A (fun y => y ∈ lo)) (extend M A D lo) hi := by
  induction hi with
  | nil => rfl
  | cons x t ih =>
    have eq : join A (fun y => y ∈ t ++ lo) =
        join (join A (fun y => y ∈ lo)) (fun y => y ∈ t) := by
      funext y; simp [join,or_assoc,or_comm]
    simp only [List.cons_append,extend,ih,eq]

/-- R is the retained basis subset, D its rows cheaper than b,
E all old rows cheaper than b. Include the cheap prefix lo in both
span tests. The residual test also includes all scan winners. -/
theorem thin (M : Rank α) (R D E : Mask α) (b : α) (hi lo : List α)
    (row : R b) (retained : Sub D R) (old : Sub D E)
    (inc : let V := join E (fun y => y ∈ lo)
           M.r V < M.r (add b V)) :
    let V := extend M R (join D (fun y => y ∈ lo)) (hi ++ lo)
    M.r V < M.r (add b V) := by
  dsimp only
  rw [append]
  apply preserve
  · intro y h
    rcases h with e|v
    · exact .inl (e.symm ▸ row)
    rcases contained M R _ lo y v with (d|a)|a
    · exact .inl (retained y d)
    · exact .inr a
    · exact .inr a
  · apply Rank.smaller _ inc
    intro y v
    rcases contained M R _ lo y v with (d|a)|a
    · exact .inl (old y d)
    · exact .inr a
    · exact .inr a

end
end LinearMatroid.ProfileThinning
