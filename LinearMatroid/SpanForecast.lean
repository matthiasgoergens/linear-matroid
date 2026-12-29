import LinearMatroid.LocalTimes

/-! Minimum lower endpoints make one-sided predictions safe to retry. -/
namespace LinearMatroid.SpanForecast
open LocalTimes TreeSpans
variable {α : Type} {M : Rank α} {w lo : α → Nat} {C P : Mask α}

def cut (w : α → Nat) (C : Mask α) (t : Nat) : Mask α :=
  fun y => C y ∧ w y ≤ t

def safe (M : Rank α) (w : α → Nat) (C P : Mask α) :=
  ∀ y, ¬ C y → ¬ P y → spans M (fun z => C z ∧ w z < w y) y

theorem drop {x : α} (ok : safe M w C P) (lt : lo x < w x)
    (sp : spans M (cut w C (lo x)) x) :
    safe M w C (fun y => P y ∧ y ≠ x) := by
  intro y nc np
  by_cases e : y = x
  · subst y
    exact fun g => sp (Rank.smaller (fun _ h => ⟨h.1, Nat.lt_of_le_of_lt h.2 lt⟩) g)
  exact ok y nc (fun h => np ⟨h,e⟩)

theorem insert {x : α} (ok : safe M w C P) :
    safe M w (add x C) (fun y => P y ∧ y ≠ x) := by
  intro y nc np g
  exact ok y (fun h => nc (.inr h)) (fun h => np ⟨h,fun e => nc (.inl e)⟩)
    (Rank.smaller (fun _ h => ⟨.inr h.1,h.2⟩) g)

variable (xs : List α) (full : ∀ x, x ∈ xs)
include full

theorem complete {x : α} (ok : safe M w C P)
    (valid : ∀ y, P y → lo y < w y) (first : ∀ y, P y → lo x ≤ lo y)
    {t : Nat} (early : t ≤ lo x) (covered : spans M (fun y => w y ≤ t) x) :
    spans M (cut w C (lo x)) x := by
  apply through xs full covered
  intro y hy
  by_cases c : C y
  · exact flat xs full (fun _ h => h) ⟨c,Nat.le_trans hy early⟩ rfl
  have out : ¬ P y := fun p => by have := valid y p; have := first y p; omega
  intro g
  apply ok y c out
  exact Rank.smaller (fun z h => ⟨h.1,by have := h.2; omega⟩) g

theorem finish (ok : safe M w C (fun _ => False)) (x : α) :
    (¬ spans M (fun y => w y < w x) x) ↔
      C x ∧ ¬ spans M (fun y => C y ∧ w y < w x) x := by
  constructor
  · intro g
    have fresh : ¬ spans M (fun y => C y ∧ w y < w x) x :=
      fun sp => g (fun gain => sp (Rank.smaller (fun _ h => h.2) gain))
    exact ⟨Classical.byContradiction fun nc => fresh (ok x nc id),fresh⟩
  rintro ⟨_,fresh⟩ sp
  apply fresh
  apply through xs full sp
  intro y hy
  by_cases c : C y
  · exact flat xs full (fun _ h => h) ⟨c,hy⟩ rfl
  exact fun g => ok y c id (Rank.smaller (fun _ h => ⟨h.1,Nat.lt_trans h.2 hy⟩) g)

/-- State indices are left misses, right misses and total surviving mass. -/

inductive Run (D : Nat) : Nat → Nat → Nat → Prop
  | start : Run D 0 0 (2^D)
  | left {l r w v} : Run D l r w → 8*v ≤ 7*w → Run D (l+1) r v
  | right {l r w v} : Run D l r w → v ≤ 2*w → Run D l (r+1) v
  | prune {l r w v} : Run D l r w → v ≤ w → Run D l r v

omit full
theorem mass {D l r w : Nat} (h : Run D l r w) :
    8^l*w ≤ 7^l*2^(D+r) := by
  induction h with
  | start => simp
  | @left l r w v _ step ih =>
    rw [Nat.pow_succ,Nat.pow_succ, Nat.mul_assoc, Nat.mul_right_comm (7^l)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_left_comm, Nat.mul_comm 7]
    exact Nat.mul_le_mul_right _ ih
  | right _ step ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ step)
    rw [Nat.mul_left_comm, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ ih
  | prune _ step ih => exact Nat.le_trans (Nat.mul_le_mul_left _ step) ih

theorem budget {D l r w b n : Nat} (h : Run D l r w)
    (trueMass : 4^b ≤ w) (last : r ≤ b+n) :
    l + r + n ≤ 6*D + 8*n + 5 := by
  have decay (i : Nat) : 7^i * 2^(i/6) ≤ 8^i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : i < 6
      · rw [show i/6 = 0 by omega, Nat.pow_zero, Nat.mul_one]
        exact Nat.pow_le_pow_left (by decide) _
      obtain ⟨j,rfl⟩ : ∃ j, i = j+6 := ⟨i-6, by omega⟩
      rw [show (j+6)/6 = j/6+1 by omega, Nat.pow_add, Nat.pow_add, Nat.pow_add,
        Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul (ih j (by omega)) (by decide)
  have a := Nat.le_trans (Nat.mul_le_mul (decay l) trueMass) (mass h)
  rw [Nat.mul_assoc,show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_add] at a
  have e := Nat.le_of_mul_le_mul_left a (by exact Nat.pow_pos (by decide))
  have : l/6 + 2*b ≤ D+r := Nat.le_of_not_gt fun lt =>
    Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) e
  omega
end LinearMatroid.SpanForecast
