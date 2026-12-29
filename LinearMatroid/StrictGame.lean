import LinearMatroid.LocalRecord
import LinearMatroid.PairCert

/-! The structural core of the winner-only game. Work on the original
lists throughout. A slice first contracts C and then restricts to X. -/
namespace LinearMatroid.StrictGame
open Classical LocalOrder LocalRecord Freeze PairCert
noncomputable section
variable {α : Type}

def rest (C : Mask α) : Mask α := fun x => ¬ C x

def misses (M : Rank α) (C X : Mask α) :=
  tally (fun x t => pick M C X x t ∧ ¬takeItem M allItems x t)

/-- A minimum-size obstruction admits no smaller nonempty slice of
rank at least half whose winners all lift on the support. -/
structure Core (E : Ground α) (M : Rank α) (law : List α → Prop) : Prop where
  large : 2 ≤ card E allItems
  half : card E allItems ≤ 2*M.r allItems
  full : ∀ xs, law xs → ∀ x, x ∈ xs
  minimal : ∀ C X : Mask α, (∀ x, X x → ¬ C x) →
    0 < card E X → card E X < card E allItems →
    (∀ xs, law xs → misses M C X xs = 0) →
    2*(M.r (join C X) - M.r C) < card E X

variable {E : Ground α} {M : Rank α} {law : List α → Prop}

theorem splitCard (E : Ground α) (C : Mask α) :
    card E C + card E (rest C) = card E allItems := by
  unfold card sizeOfMask
  induction E.xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : C x <;> simp [tally, rest, allItems, h] at * <;> omega

theorem lift (M : Rank α) (C : Mask α) (x : α) (t : List α)
    (a : pick M C (rest C) x t) : takeItem M allItems x t := by
  refine ⟨trivial, Rank.smaller ?_ a.2⟩
  intro y h
  by_cases u : C y
  · exact .inl u
  · exact .inr ⟨h.1,u⟩

theorem margin (h : Core E M law) (C : Mask α)
    (pos : 0 < card E C) (lt : card E C < card E allItems) :
    2*(M.r allItems - M.r C) < card E (rest C) ∧ card E C < 2*M.r C := by
  have := splitCard E C
  have z (xs : List α) : misses M C (rest C) xs = 0 := by
    induction xs with
    | nil => rfl
    | cons x t ih =>
      have a := lift M C x t
      unfold misses at *
      rw [tally,ih]
      grind
  have k := h.minimal C (rest C) (fun _ a => a) (by omega) (by omega) (fun xs _ => z xs)
  rw [show join C (rest C) = allItems by
    funext x; exact propext ⟨fun _ => trivial,fun _ => em (C x)⟩] at k
  have := h.half
  omega

theorem balance (h : Core E M law) (x : α) : card E allItems = 2*M.r allItems := by
  let Z : Mask α := fun _ => False
  have zero : card E Z = 0 := by
    unfold card sizeOfMask
    induction E.xs with
    | nil => rfl
    | cons y t ih => simp [tally,Z] at *; exact ih
  have one := fresh E (x := x) (S := Z) (by simp [Z])
  have a := h.large
  have b := (margin h (add x Z) (by omega) (by omega)).1
  have c := splitCard E (add x Z)
  have d := (M.step x Z).2
  have e : M.r Z = 0 := M.zero
  have := h.half
  omega

theorem slack (h : Core E M law) (X : Mask α)
    (pos : 0 < card E X) (lt : card E X < card E allItems) :
    ∃ xs, law xs ∧ hits M X xs < M.r X := by
  apply Classical.byContradiction
  intro no
  let Z : Mask α := fun _ => False
  have a := h.minimal Z X (by simp [Z]) pos lt (by
    intro xs s
    have b := (slice M Z X (by simp [Z]) xs (h.full xs s)).2
    rw [show join Z X = X by funext x; simp [join,Z]] at b
    have c : ¬ hits M X xs < M.r X := fun p => no ⟨xs,s,p⟩
    unfold misses
    omega)
  rw [show join Z X = X by funext x; simp [join,Z], show M.r Z = 0 from M.zero] at a
  have := (margin h X pos lt).2
  omega

/-- Deleting everything outside a cover of the possible contraction
winners preserves the entire scan, order by order. -/
theorem trim (M : Rank α) (C X : Mask α) (apart : ∀ x, X x → ¬ C x)
    (xs : List α) (covered : tally (fun x t => pick M C (rest C) x t ∧ ¬ X x) xs = 0) :
    M.r (pool C X xs) = M.r (pool C (rest C) xs) ∧ misses M C X xs = 0 := by
  have stay (x : α) (t : List α) (a : pick M C (rest C) x t) (b : X x) :
      pick M C X x t :=
    ⟨b,Rank.smaller (fun y p => Or.imp id (fun h => ⟨h.1,apart y h.2⟩) p) a.2⟩
  unfold misses
  induction xs with
  | nil => exact ⟨congrArg M.r (by funext y; simp [pool,seen]),rfl⟩
  | cons x t ih =>
    rw [tally] at covered
    obtain ⟨r,z⟩ := ih (by omega)
    have a := total M C X t
    have b := total M C (rest C) t
    have c := total M C X (x::t)
    have d := total M C (rest C) (x::t)
    have sub : Sub (pool C X (x::t)) (pool C (rest C) (x::t)) :=
      fun y p => Or.imp id (fun h => ⟨h.1,apart y h.2⟩) p
    have le : M.r (pool C X (x::t)) ≤ M.r (pool C (rest C) (x::t)) := by
      have q := total M (pool C X (x::t)) (pool C (rest C) (x::t)) (x::t)
      have eq : pool (pool C X (x::t)) (pool C (rest C) (x::t)) (x::t) =
          pool C (rest C) (x::t) := by
        funext y
        exact propext ⟨fun p => p.elim (sub y) And.right, fun p => by
          rcases p with p|p
          · exact .inl (.inl p)
          · exact .inr ⟨p.1,.inr p⟩⟩
      rw [eq] at q
      omega
    rw [tally] at c d ⊢
    have := stay x t
    have := lift M C x t
    grind

theorem survivors (h : Core E M law) (C X : Mask α)
    (apart : ∀ x, X x → ¬ C x) (pos : 0 < card E X)
    (lt : card E X < card E allItems) (xs : List α) (mem : law xs)
    (cover : ∀ ys, law ys → tally (fun x t => pick M C (rest C) x t ∧ ¬ X x) ys = 0) :
    2*(M.r allItems - M.r C) < card E X := by
  have a := h.minimal C X apart pos lt (fun ys p => (trim M C X apart ys (cover ys p)).2)
  have b := (trim M C X apart xs (cover xs mem)).1
  have full := h.full xs mem
  rw [show pool C X xs = join C X by funext x; simp [pool,seen,join,full],
      show pool C (rest C) xs = allItems by
        funext x; simp [pool,rest,seen,allItems,full]; exact em (C x)] at b
  rwa [b] at a

theorem price (q wrong localWrong cost : Rat) (lifted : wrong ≤ localWrong)
    (hard : q ≤ 32*wrong + cost) : q ≤ 32*localWrong + cost := by grind

end
end LinearMatroid.StrictGame
