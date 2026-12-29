import LinearMatroid.LocalTimes
import LinearMatroid.ReleaseTail

/-! A projection supplies row winners despite common outstanding keys.
All orders in the counting argument list dearer labels first. -/
namespace LinearMatroid.ReleaseScreen
open Classical LocalOrder LocalTimes LaminarScreen ReleaseTail
variable {α : Type}

/-- If the surviving outsiders are spanned by the learned flat and
earlier rows, a positive row in the contraction lifts to the release. -/
theorem liftRow (xs : List α) (full : ∀ y, y ∈ xs) (M Q : Rank α)
    (quot : ∀ A y, spans M A y → spans Q A y)
    (T H P : Mask α) (x : α)
    (cover : ∀ y, P y → ¬ T y → spans Q (fun z => H z ∨ (T z ∧ P z)) y)
    (gain : ¬ spans Q (fun z => H z ∨ (T z ∧ P z)) x) :
    ¬ spans M P x := by
  intro no
  apply gain
  refine through xs full (quot P x no) ?_
  intro y hy
  by_cases h : T y
  · exact TreeSpans.flat xs full (fun _ e => e) (Or.inr ⟨h,hy⟩) rfl
  exact cover _ hy h

/-- Growing the paid set can only remove projected row winners. -/
theorem shrink (Q : Rank α) (H K T : Mask α) (sub : Sub H K)
    (x : α) (t : List α) (h : pick Q K T x t) : pick Q H T x t :=
  ⟨h.1, Rank.smaller (fun y e => e.imp (sub y) id) h.2⟩

/-- A single restoration bill for an arbitrary union of lifted rows.
A is the surviving ground, D the deleted keys. -/
theorem restore (M : Rank α) (A D T : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (partition : ∀ x, A x ↔ ¬D x)
    (rows : Sub T A) :
    tally (fun x t => T x ∧ takeItem M A x t) xs ≤
    tally (fun x t => T x ∧ takeItem M allItems x t) xs + sizeOfMask D xs := by
  have aux (ys : List α) :
      tally (fun x t => T x ∧ takeItem M A x t) ys + tally (takeItem M allItems) ys ≤
      tally (fun x t => T x ∧ takeItem M allItems x t) ys + sizeOfMask D ys +
      tally (takeItem M A) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have h : A x → takeItem M allItems x t → takeItem M A x t :=
        fun a => restrict_take (fun _ _ => trivial) a
      have := partition x
      have := rows x
      simp only [sizeOfMask, tally] at *
      grind
  have inc := rankMono M xs full (U := seen A xs)
    (V := seen allItems xs) (fun _ h => ⟨h.1,trivial⟩)
  have bound := aux xs
  rw [greedy_rank, greedy_rank] at bound
  omega

/-- Independently forcing the queried row on costs exactly a factor p. -/
theorem force (p : Rat) (f : Mask α → Rat) (x : α) (xs : List α)
    (nd : xs.Nodup) (mem : x ∈ xs) (S : Mask α) (absent : ¬ S x) :
    mean p (fun A => if A x then f A else 0) xs S =
    p * mean p (fun A => f (add x A)) xs S := by
  induction xs generalizing S with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with e | m
    · subst y
      have aux (zs : List α) (h : x ∉ zs) (A : Mask α) (a : ¬ A x) :
          mean p (fun U => if U x then f U else 0) zs A = 0 ∧
          mean p (fun U => if U x then f U else 0) zs (add x A) =
            mean p (fun U => f (add x U)) zs A ∧
          mean p (fun U => f (add x U)) zs (add x A) =
            mean p (fun U => f (add x U)) zs A := by
        induction zs generalizing A with
        | nil =>
          have eq : add x (add x A) = add x A := by funext z; simp [add]
          simp [mean,eq,a,show add x A x from Or.inl rfl]
        | cons z zs ind =>
          simp only [List.mem_cons,not_or] at h
          have u := ind h.2 A a
          have v := ind h.2 (add z A) (by simp [add,h.1,a])
          have eq : add z (add x A) = add x (add z A) := by
            funext j; simp [add,or_left_comm]
          simp only [mean,eq,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2]
          simp [avg] <;> grind
      obtain ⟨a,b,c⟩ := aux ys fresh S absent
      simp only [mean,a,b,c,avg]
      grind
    · have ne : x ≠ y := fun e => fresh (e ▸ m)
      rw [mean, mean, ih nd m S absent, ih nd m (add y S) (by simp [add,ne,absent])]
      unfold avg
      grind

/-- From pilot score through restoration to expected fresh nominations. -/
theorem select (p W score seen missed err : Rat)
    (transfer : score ≤ seen + missed) (sample : seen ≤ p * W + err)
    (few : missed ≤ err) : score - 2*err ≤ p * W := by grind

end LinearMatroid.ReleaseScreen
