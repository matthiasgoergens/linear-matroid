import LinearMatroid.DropMerge

/-! Testing a single residual inside a sampled packet. -/
namespace LinearMatroid.SignedJumps
open CountCover CountRepair SwapComponents DropMerge
variable {α β : Type} (f : Poly α)

/-- Packet gains are submodular wherever the background is modular. -/
theorem onFlat (T A B : Mask α)
    (eq : f.f (cap A B) + f.f (cup A B) = f.f A + f.f B) :
    gain f T (cap A B) + gain f T (cup A B) ≤ gain f T A + gain f T B := by
  have h := f.sub (cup T A) (cup T B)
  change f.f (cap (cup T A) (cup T B)) + f.f (cup (cup T A) (cup T B)) ≤ _ at h
  rw [show cap (cup T A) (cup T B) = cup T (cap A B) by funext x; unfold cap cup; grind,
      show cup (cup T A) (cup T B) = cup T (cup A B) by funext x; unfold cup; grind] at h
  have m (S : Mask α) := f.mono S (cup T S) (fun _ z => Or.inr z)
  have := m A
  have := m B
  have := m (cap A B)
  have := m (cup A B)
  unfold gain
  omega

/-- L maps late columns to the packets remaining after upward closure.
The hypotheses allow an optional permanently late column. -/
structure Background where
  L : Mask β → Mask α
  rev {Y Z} : Sub Y Z → Sub (L Z) (L Y)
  union (Y Z) : L (cup Y Z) = cap (L Y) (L Z)
  flat (Y Z) : f.f (cap (L Y) (L Z)) + f.f (cup (L Y) (L Z)) =
    f.f (L Y) + f.f (L Z)

variable (q : Background (β := β) f)

theorem increasing (T : Mask α) {Y Z : Mask β} (h : Sub Y Z) :
    gain f T (q.L Y) ≤ gain f T (q.L Z) := antitone f T (q.rev h)

theorem submodular (T : Mask α) (Y Z : Mask β) :
    gain f T (q.L (cap Y Z)) + gain f T (q.L (cup Y Z)) ≤
      gain f T (q.L Y) + gain f T (q.L Z) := by
  have s : Sub (cup (q.L Y) (q.L Z)) (q.L (cap Y Z)) := by
    intro x hx
    exact hx.elim (q.rev (fun _ h => h.1) x) (q.rev (fun _ h => h.2) x)
  rw [q.union]
  have := antitone f T s
  have := onFlat f T _ _ (q.flat Y Z)
  omega

/-- Two queries isolate the increment even if the packet errors cancel. -/
theorem isolate (A T : Mask α) (x : α) :
    gain f (add x T) A = gain f T A + inc f x (cup T A) := by
  have := f.mono A (cup T A) (fun _ h => Or.inr h)
  have := f.mono (cup T A) (add x (cup T A)) (fun _ h => Or.inr h)
  unfold gain inc
  rw [show cup (add x T) A = add x (cup T A) by funext z; unfold cup add; grind]
  omega

theorem positive (A T P : Mask α) (x : α) (y : Nat)
    (early : Sub A P) (pred : Sub T P) (off : ¬ P x) (err : y < inc f x P) :
    gain f T A + y < gain f (add x T) A := by
  rw [isolate]
  have s : Sub (cup T A) P := fun z h => h.elim (pred z) (early z)
  have := dr f x s off
  omega

end LinearMatroid.SignedJumps
