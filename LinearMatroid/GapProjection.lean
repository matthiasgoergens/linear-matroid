import LinearMatroid.GapCapacity

/-! Test a gap in the actual order. Every projection win is global.
For sparse outsider sets the very same skipped rows obey every test. -/
namespace LinearMatroid.GapProjection
open Classical LocalOrder Freeze
noncomputable section
variable {α : Type}

def test (M : Rank α) (W Q Y : Mask α) :=
  pick M (fun x => W x ∧ ¬Q x) (join Q Y)

def miss (M : Rank α) (W Y : Mask α) (x : α) (t : List α) :=
  W x ∧ ¬takeItem M (join W Y) x t

theorem projected (M : Rank α) (W Q Y : Mask α) (sub : Sub Q W)
    (x : α) (t : List α) (yes : test M W Q Y x t) :
    takeItem M (join W Y) x t := by
  refine ⟨Or.imp (sub x) id yes.1, Rank.smaller ?_ yes.2⟩
  rintro y ⟨mem,w|y'⟩
  · by_cases h : Q y
    · exact .inr ⟨mem,.inl h⟩
    · exact .inl ⟨w,h⟩
  · exact .inr ⟨mem,.inr y'⟩

theorem global (M : Rank α) (W Q : Mask α) (sub : Sub Q W)
    (x : α) (t : List α) (yes : test M W Q (fun z => ¬W z) x t) :
    takeItem M allItems x t := by
  have h := projected M W Q _ sub x t yes
  rw [show join W (fun z => ¬W z) = allItems by
    funext y; simp [join,allItems,Classical.em]] at h
  exact h

theorem actualLoss (M : Rank α) (W Y : Mask α) (x : α) (t : List α)
    (lost : miss M W Y x t) : W x ∧ ¬takeItem M allItems x t :=
  ⟨lost.1,fun h => lost.2 (restrict_take (fun _ _ => trivial) (.inl lost.1) h)⟩

theorem count (M : Rank α) (W Y : Mask α) (xs : List α)
    (disj : ∀ x, Y x → ¬W x)
    (basis : M.r (seen (join W Y) xs) = sizeOfMask W xs)
    (win : ∀ x t, (∃ a, xs = a ++ x::t) → Y x → takeItem M allItems x t) :
    tally (miss M W Y) xs = sizeOfMask Y xs := by
  have eq : sizeOfMask W xs + sizeOfMask Y xs =
      tally (miss M W Y) xs + tally (takeItem M (join W Y)) xs := by
    clear basis
    unfold sizeOfMask
    induction xs with
    | nil => rfl
    | cons x t ih =>
      specialize ih (fun y u ⟨a,h⟩ => win y u ⟨x::a,by simp [h]⟩)
      have h : Y x → takeItem M (join W Y) x t := fun y =>
        restrict_take (fun _ _ => trivial) (.inr y) (win _ _ ⟨[],rfl⟩ y)
      have e : takeItem M (join W Y) x t → W x ∨ Y x := fun u => u.1
      have := disj x
      simp only [tally,miss] at *
      grind
  rw [greedy_rank,basis] at eq
  omega

theorem localBound (M : Rank α) (W Q Y : Mask α) (xs : List α)
    (sub : Sub Q W) (disj : ∀ x, Y x → ¬W x)
    (basis : tally (test M W Q Y) xs = sizeOfMask Q xs) :
    tally (fun x t => Q x ∧ miss M W Y x t) xs ≤
      tally (fun x t => Y x ∧ test M W Q Y x t) xs := by
  suffices tally (fun x t => Q x ∧ miss M W Y x t) xs + tally (test M W Q Y) xs ≤
      sizeOfMask Q xs + tally (fun x t => Y x ∧ test M W Q Y x t) xs by omega
  clear basis
  unfold sizeOfMask
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    have h := projected M W Q Y sub x t
    have e : test M W Q Y x t → Q x ∨ Y x := fun u => u.1
    have := disj x
    have := sub x
    simp only [tally,miss] at *
    grind

theorem credit {actual localSum allowance paid extra : Nat}
    (counted : actual = paid + extra)
    (bound : actual ≤ localSum + allowance) :
    extra ≤ localSum - paid + allowance := by omega
end
end LinearMatroid.GapProjection
