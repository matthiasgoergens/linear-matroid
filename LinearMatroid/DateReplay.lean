import LinearMatroid.ReleaseGaps

/-! Several simultaneous dated scans. The same span can be learned
with one parent and replayed with a later parent at smaller cost. -/
namespace LinearMatroid.DateReplay
open Classical LocalTimes LocalOrder LaminarScreen OrderedRelease Freeze
variable {α : Type} {M : Rank α}

def same (M : Rank α) (A B : Mask α) :=
  ∀ x, spans M A x ↔ spans M B x

theorem widen (xs : List α) (full : ∀ x, x ∈ xs)
    {A B : Mask α} (h : same M A B) (C : Mask α) :
    same M (join C A) (join C B) := by
  have aux {U V : Mask α} (inc : ∀ x, spans M U x → spans M V x)
      (x : α) (s : spans M (join C U) x) : spans M (join C V) x := by
    apply through xs full s
    rintro z (e|e)
    · exact TreeSpans.flat xs full (fun _ a => a) (.inl e) rfl
    have p := inc z (TreeSpans.flat xs full (fun _ a => a) e rfl)
    exact fun g => p (Rank.smaller (fun _ a => Or.inr a) g)
  exact fun x => ⟨aux (fun z => (h z).mp) x,aux (fun z => (h z).mpr) x⟩

/-- Replay a summary over any larger floor. -/
theorem replay (xs : List α) (full : ∀ x, x ∈ xs)
    {A B Y : Mask α} {t : List α} (sub : Sub A B)
    (cover : ∀ y, Y y → spans M (fun z => A z ∨ z ∈ t) y)
    (real : ∀ z ∈ t, Y z) :
    same M (fun z => B z ∨ z ∈ t) (join B Y) := by
  intro x
  constructor
  · exact fun s g => s (Rank.smaller (fun z a => a.imp_right (real z)) g)
  · intro s
    apply through xs full s
    rintro y (e|e)
    · exact TreeSpans.flat xs full (fun _ a => a) (Or.inl e) rfl
    exact fun g => cover y e (Rank.smaller (fun z a => a.imp_left (sub z)) g)

/-- The summary length is exactly the rank increment on the floor
where it was made. -/
theorem bill (xs : List α) (full : ∀ x, x ∈ xs)
    {A Y : Mask α} {t : List α} (fresh : Fresh M A t)
    (cover : ∀ y, Y y → spans M (fun z => A z ∨ z ∈ t) y)
    (real : ∀ z ∈ t, Y z) :
    M.r A + t.length = M.r (join A Y) := by
  rw [← ReleaseGaps.freshRank fresh]
  apply Nat.le_antisymm
  · exact rankMono M xs full (fun z a => a.imp_right (real z))
  · have inc := rankMono M xs full (U := join A Y)
      (V := fun z => (A z ∨ z ∈ t) ∨ Y z)
      (fun _ a => a.imp_left Or.inl)
    rw [TreeSpans.absorbed xs full cover] at inc
    exact inc

/-- Moving to a later parent or contracting more rows cannot
increase the bill for an unchanged demand. -/
theorem later (xs : List α) (full : ∀ x, x ∈ xs)
    {A B Y : Mask α} {t : List α} (sub : Sub A B)
    (fresh : Fresh M A t)
    (cover : ∀ y, Y y → spans M (fun z => A z ∨ z ∈ t) y)
    (real : ∀ z ∈ t, Y z) :
    M.r (join B Y) ≤ M.r B + t.length := by
  have := dr M xs full sub Y
  have := bill xs full fresh cover real
  omega

/-- Finite geometric branching for a skipped prefix of up to k hits.
Clear denominators by 2^k. -/
def mass : Nat → Nat
  | 0 => 1
  | k+1 => 2^(k+1) + mass k

theorem skipMass (k : Nat) : mass k + 1 = 2 * 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mass, Nat.pow_succ]; omega

end LinearMatroid.DateReplay
