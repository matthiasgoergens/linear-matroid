import LinearMatroid.ChainProbe
import LinearMatroid.RankColours
import LinearMatroid.DirectExchange

/-! A single row may be charged through different starting ideals.
Only the rank beyond nested parts of those witnesses needs payment. -/
namespace LinearMatroid.RowVariation
open Freeze DirectExchange
variable {α : Type} {M : Rank α} {t x : α} {R U V L J : Mask α} {n : Nat}

/-- L is the retained part of the actual context J immediately before
the row centre t kills x. R supplies whatever L does not span in J. -/
structure Charge (M : Rank α) (t : α) (R L J : Mask α) (x : α) : Prop where
  live : raises M x J
  dead : ¬ raises M x (add t J)
  lower : Sub L J
  upper : M.r (join (join L R) J) = M.r (join L R)

/-- The next lower context contains L and x. Gaps between charges
and changes of ideal are permitted. -/
inductive Trace (M : Rank α) (t : α) (R : Mask α) : Mask α → Nat → Prop where
  | stop (U : Mask α) : Trace M t R U 0
  | step {U L J : Mask α} {x : α} {n : Nat} : Sub U L → Charge M t R L J x →
      Trace M t R (add x L) n → Trace M t R U (n+1)

variable (xs : List α) (full : ∀ i, i ∈ xs)
include xs full

theorem lift (c : Charge M t R L J x) :
    ¬raises M x (join L (add t R)) := by
  let B := join L R
  have sub : Sub B (join B J) := fun _ h => Or.inl h
  have a := M.diminish t B _ sub
  have b : M.r (join B J) = M.r B := c.upper
  have dead : ¬raises M x (add t (join B J)) :=
    fun w => c.dead (Rank.smaller (fun _ h => h.imp_right Or.inr) w)
  have eq : join L (add t R) = add t B := by funext i; unfold B join add; grind
  rw [eq]
  have le := RankColours.monotone M xs full (U := add x (add t B))
    (V := add x (add t (join B J))) (fun _ h => h.imp_right (Or.imp_right Or.inl))
  unfold raises at *
  omega

theorem bound (h : Trace M t R U n) :
    n + M.r U ≤ M.r (join U (add t R)) := by
  induction h with
  | stop U =>
    rw [Nat.zero_add]
    exact RankColours.monotone M xs full (fun _ h => Or.inl h)
  | @step U L J x n sub c _ ih =>
    have a : M.r L < M.r (add x L) := Rank.smaller c.lower c.live
    have b := lift xs full c
    have d := dr M xs full sub (add t R)
    have eq : join (add x L) (add t R) = add x (join L (add t R)) := by
      funext i; unfold join add; grind
    rw [eq] at ih
    unfold raises at b
    omega

theorem variation (h : Trace M t R U n) :
    n ≤ 1 + (M.r (join U R) - M.r U) := by
  have b := bound xs full h
  have eq : join U (add t R) = add t (join U R) := by funext i; unfold join add; grind
  rw [eq] at b
  have := M.step t (join U R)
  omega

theorem nested (h : Trace M t (fun _ => False) U n) : n ≤ 1 := by
  have a := variation xs full h
  rw [show join U (fun _ => False) = U by funext i; simp [join]] at a
  omega

end LinearMatroid.RowVariation

namespace LinearMatroid.RowVariation.Weighted
open ChainProbe
variable {α : Type} [DecidableEq α]

/-- Each row has its own depth. Charge its whole depth if the record
can still reverse its forecast on this row. -/
inductive Pass (a : α) : List α → Nat → Nat → List α → Prop
  | nil (xs) : Pass a xs 0 0 xs
  | step {xs ys zs m d p q} (b : Nat) (f : α → Nat) (t : Tree α)
      (perm : List.Perm ys xs)
      (small : 2^b * (run p t).length ≤ ys.length)
      (keep : flip p q (f a) → ys.count a ≤ (run p t).count a)
      (rest : Pass a (xs ++ copies (run p t) (2^b)) m d zs) :
      Pass a xs (m+1) (if decide (f a ≤ p) == decide (f a ≤ q) then d else d+b) zs

theorem budget {m d : Nat} {a : α} {xs zs : List α}
    (tr : Pass a xs m d zs) :
    zs.length ≤ 2^m * xs.length ∧ 2^d * xs.count a ≤ zs.count a := by
  induction tr with
  | nil => simp
  | @step xs ys zs m d p q b f t perm small keep rest ih =>
    obtain ⟨u,v⟩ := ih
    rw [List.length_append,copies_len] at u
    rw [List.count_append,copies_count] at v
    rw [perm.length_eq] at small
    constructor
    · rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans u (Nat.mul_le_mul_left _ (by omega))
    · split
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) v
      next e =>
        have h := keep (by unfold ChainProbe.flip; simpa using e)
        rw [perm.count_eq] at h
        rw [Nat.pow_add,Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ h)
          (Nat.le_add_left _ _))) v

theorem errors {m d h : Nat} {a : α} {xs zs : List α}
    (tr : Pass a xs m d zs) (mem : a ∈ xs) (menu : xs.length ≤ 2^h) :
    d ≤ m+h := by
  obtain ⟨u,v⟩ := budget tr
  have pos : 1 ≤ xs.count a := List.count_pos_iff.mpr mem
  have le : 2^d ≤ 2^m * 2^h := Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
    (Nat.le_trans v (Nat.le_trans List.count_le_length (Nat.le_trans u (Nat.mul_le_mul_left _ menu))))
  rw [← Nat.pow_add] at le
  exact Nat.le_of_not_gt fun z => Nat.not_lt_of_ge le (Nat.pow_lt_pow_right (by decide) z)

end LinearMatroid.RowVariation.Weighted
