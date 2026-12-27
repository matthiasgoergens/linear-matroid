import Std

/-! Decoding a hidden split of a Boolean cube by coordinate contests. -/
namespace LinearMatroid.CubeDecode

variable {α : Type}

def count (xs : List α) (p : α → Bool) : Nat := (xs.filter p).length

private theorem mono (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : count xs p ≤ count xs q := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    specialize h a
    unfold count at *
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at * <;> omega

private theorem strict (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true)
    (a : α) (ha : a ∈ xs) (hp : p a = false) (hq : q a = true) :
    count xs p < count xs q := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · have le := mono xs p q h
      unfold count at *
      simp [hp,hq]
      omega
    · specialize ih hm
      specialize h b
      unfold count at *
      cases hb : p b <;> cases hc : q b <;> simp [hb,hc] at * <;> omega

/-- No assumption on contests within either class. -/
theorem split (xs : List α) (free : α → Bool) (wins : α → α → Bool)
    (cross : ∀ i j, free i = false → free j = true →
      wins i j = true ∧ wins j i = false)
    (self : ∀ i, wins i i = false) (i : α) (hi : i ∈ xs) :
    count xs (wins i) < count xs free ↔ free i = true := by
  cases h : free i with
  | false =>
    have le := mono xs free (wins i) (fun j hj => (cross i j h hj).1)
    simp [Nat.not_lt_of_ge le]
  | true =>
    exact iff_of_true (strict xs (wins i) free (by
      intro j hj
      cases e : free j with
      | true => rfl
      | false => simp [(cross j i e h).2] at hj) i hi (self i) h) rfl

/-- A mismatched comparison between two indices with opposite i,j bits
requires a moved endpoint. Here u and v range over the two disjoint
faces of the cube. -/
theorem badProbes (xs : List α) (wrong left right : α → Bool)
    (fault : ∀ x, wrong x = true → left x = true ∨ right x = true) :
    count xs wrong ≤ count xs left + count xs right := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    specialize fault a
    unfold count at *
    cases hw : wrong a <;> cases hl : left a <;> cases hr : right a <;>
      simp [hw,hl,hr] at * <;> omega

/-- Clear denominators in the union bound D² (16 h/N)^(3D+5)
≤ (h/N) 2^(-D) for a lightly damaged node. -/
theorem light (D h N : Nat) (sparse : 32*h ≤ N) :
    D * D * (16*h)^(3*D+5) * 2^D ≤ h * N^(3*D+4) := by
  have le : D ≤ 2^D := Nat.le_of_lt Nat.lt_two_pow_self
  have coeff : D * D * 16 * 2^D ≤ 2^(3*D+4) := by
    rw [show 3*D+4 = D+D+4+D by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le))
  rw [Nat.pow_succ (16*h) (3*D+4)]
  calc
    _ = h * ((D * D * 16 * 2^D) * (16*h)^(3*D+4)) := by
      ac_rfl
    _ ≤ h * (2^(3*D+4) * (16*h)^(3*D+4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ coeff)
    _ = h * (2*(16*h))^(3*D+4) := by rw [← Nat.mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- On common labels winners can only disappear after inserting exceptions.
Charge a missed exceptional winner only if the other order did not take it. -/
theorem misses (commonRank fullRank otherMoved movedOnly lost h : Nat)
    (rank : commonRank ≤ fullRank)
    (deficit : lost + fullRank ≤ commonRank + otherMoved)
    (disjoint : movedOnly + otherMoved ≤ h) :
    movedOnly + lost ≤ h := by omega

end LinearMatroid.CubeDecode
