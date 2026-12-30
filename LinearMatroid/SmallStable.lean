import LinearMatroid.StablePivots
import LinearMatroid.SpanForecast

/-! Restoring released rows after solving the outsider-only projections.
Only comparisons within the two retained pools are needed. -/
namespace LinearMatroid.SmallStable
open LocalTimes TreeSpans
variable {α : Type}

def wins (M : Rank α) (w : α → Nat) (C X : Mask α) (i : α) :=
  X i ∧ ¬ spans M (fun j => C j ∨ (X j ∧ w j < w i)) i

theorem covered (M : Rank α) (w : α → Nat) (C X U : Mask α)
    (cover : Sub (wins M w C X) U) (x : α) (hx : X x) (out : ¬ U x) :
    spans M (fun j => C j ∨ (X j ∧ w j < w x)) x :=
  Classical.byContradiction fun h => out (cover x ⟨hx,h⟩)

/-- The same pool works against any interleaving of the restored keys. -/
theorem restore (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
    (w : α → Nat) (C X U R : Mask α) (sub : Sub U X)
    (cover : Sub (wins M w C X) U) :
    wins M w C (Freeze.join X R) = wins M w C (Freeze.join U R) := by
  have small : Sub (Freeze.join U R) (Freeze.join X R) :=
    fun i h => h.imp_left (sub i)
  have chain (i : α) (k : X i) (no : ¬ U i) :
      spans M (fun j => C j ∨ (U j ∧ w j < w i)) i := by
    induction i using WellFounded.induction (measure (fun i => w i)).wf with
    | h i ih =>
      apply through xs full (covered M w C X U cover i k no)
      rintro j (c|⟨x,l⟩)
      · exact flat xs full (fun _ h => h) (Or.inl c) rfl
      by_cases u : U j
      · exact flat xs full (fun _ h => h) (Or.inr ⟨u,l⟩) rfl
      intro gain
      exact ih j l x u (Rank.smaller (by
        rintro y (b|⟨a,z⟩)
        · exact Or.inl b
        · exact Or.inr ⟨a,Nat.lt_trans z l⟩) gain)
  funext i
  apply propext
  constructor
  · rintro ⟨x,winner⟩
    refine ⟨?_,fun sp => winner (fun gain => sp (Rank.smaller
      (fun y h => h.imp_right (fun a => ⟨small y a.1,a.2⟩)) gain))⟩
    rcases x with b|b
    · have a : U i := cover i ⟨b,fun sp => winner (fun gain => sp
        (Rank.smaller (fun _ h => h.imp_right (fun t => ⟨Or.inl t.1,t.2⟩)) gain))⟩
      exact .inl a
    · exact .inr b
  · rintro ⟨x,winner⟩
    refine ⟨small i x,fun sp => winner (through xs full sp ?_)⟩
    rintro j (c|⟨a,l⟩)
    · exact flat xs full (fun _ h => h) (Or.inl c) rfl
    by_cases b : Freeze.join U R j
    · exact flat xs full (fun _ h => h) (Or.inr ⟨b,l⟩) rfl
    have k : X j := a.resolve_right (fun u => b (.inr u))
    intro gain
    exact chain j k (fun u => b (.inl u)) (Rank.smaller (by
      rintro y (c|⟨u,t⟩)
      · exact Or.inl c
      · exact Or.inr ⟨Or.inl u,Nat.lt_trans t l⟩) gain)

/-- A search on the two retained pools sees every stable pair in the
requested family, and accepts no false ones. -/
theorem screen (f g f' g' : Mask α → Mask α) (U V : Mask α)
    (A X : Mask α) (left : Sub (f A) U) (right : Sub (g X) V)
    (one : Sub A V → f' A = f A) (two : Sub X U → g' X = g X) :
    (f A = X ∧ g X = A) ↔
      (Sub A V ∧ Sub X U ∧ f' A = X ∧ g' X = A) := by
  constructor
  · rintro ⟨a,b⟩
    rw [a] at left
    rw [b] at right
    exact ⟨right,left,(one right).trans a,(two left).trans b⟩
  · rintro ⟨p,q,a,b⟩
    exact ⟨(one p).symm.trans a,(two q).symm.trans b⟩

end LinearMatroid.SmallStable
