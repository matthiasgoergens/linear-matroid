import LinearMatroid.Cover

/-! Fix a greedy order, preferred first. For the rank test of one
inside element, retain all earlier inside elements and contract exactly
the outside winners from the entire order. -/
namespace LinearMatroid.Deferred
open Classical
noncomputable section
variable {α : Type} (M : Rank α) (B : Mask α)

def jump (x : α) (P : Mask α) := M.r P < M.r (add x P)

def keepAt (early : Bool) (y : α) (P : Mask α) :=
  if B y then jump M y P else early = true

/-- Process a segment, inserting all labels into the greedy history P.
The second accumulator K retains outside winners, plus every inside
label when early is true. -/
def scan (early : Bool) : List α → Mask α → Mask α → Mask α
  | [], _, K => K
  | y::ys, P, K =>
    let keep := keepAt M B early y P
    scan early ys (add y P) (if keep then add y K else K)

def extend : List α → Mask α → Mask α
  | [], P => P
  | y::ys, P => extend ys (add y P)

private theorem commute (x y : α) (P : Mask α) : add x (add y P) = add y (add x P) := by
  funext z
  simp only [add, or_left_comm]

def same (K P : Mask α) := ∀ Z : Mask α, M.r (fun x => K x ∨ Z x) = M.r (fun x => P x ∨ Z x)

private theorem early_rank (ys : List α) (P K : Mask α) (h : Sub K P)
    (eq : same M K P) :
    Sub (scan M B true ys P K) (extend ys P) ∧
    same M (scan M B true ys P K) (extend ys P) := by
  induction ys generalizing P K with
  | nil => exact ⟨h,eq⟩
  | cons y ys ih =>
    simp only [scan,extend]
    split
    next =>
      apply ih
      · intro z hz
        exact Or.imp_right (h z) hz
      · intro Z
        simpa only [add,or_assoc,or_left_comm,or_comm] using eq (add y Z)
    next no =>
      apply ih
      · exact fun z hz => Or.inr (h z hz)
      · have miss : ¬ jump M y P := by
          intro hy
          exact no (by simp [keepAt,hy])
        intro Z
        rw [eq Z]
        have d := M.diminish y P (fun x => P x ∨ Z x) (fun _ h => Or.inl h)
        have s := M.step y (fun x => P x ∨ Z x)
        have e : (fun x => add y P x ∨ Z x) = add y (fun x => P x ∨ Z x) := by
          funext x; simp [add,or_assoc]
        rw [e]
        unfold jump at miss
        omega

private theorem late_rank (ys : List α) (x : α) (P K : Mask α) (h : Sub (add x K) P) :
    jump M x (scan M B false ys P K) ↔ jump M x K := by
  induction ys generalizing P K with
  | nil => rfl
  | cons y ys ih =>
    simp only [scan]
    split
    next keep =>
      have j : jump M y P := by
        by_cases b : B y <;> simp [keepAt,b] at keep <;> exact keep
      have u := Rank.smaller h j
      have v := Rank.smaller (A:=K) (fun z hz => h z (.inr hz)) j
      have eq : jump M x (add y K) ↔ jump M x K := by
        unfold jump
        rw [commute x y]
        have := M.step y (add x K)
        have := M.step y K
        omega
      refine (ih _ _ ?_).trans eq
      rw [commute x y]
      exact fun z hz => Or.imp_right (h z) hz
    next => exact ih _ _ (fun z hz => Or.inr (h z hz))

theorem contract_outside (before after : List α) (x : α) (P : Mask α) :
    let H := extend before P
    let K := scan M B true before P P
    jump M x (scan M B false after (add x H) K) ↔ jump M x H := by
  obtain ⟨sub,eq⟩ := early_rank M B before P P (fun _ h => h) (fun _ => rfl)
  dsimp only
  rw [late_rank M B after x (add x (extend before P)) _ (fun z hz => Or.imp_right (sub z) hz)]
  have r := eq (fun _ => False)
  have s := eq (fun z => z = x)
  simp only [or_false] at r
  unfold jump
  rw [r]
  have h : M.r (add x (scan M B true before P P)) = M.r (add x (extend before P)) := by
    unfold add
    simpa only [or_comm] using s
  rw [h]

end
end LinearMatroid.Deferred
