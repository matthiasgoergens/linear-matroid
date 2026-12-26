import LinearMatroid.HiddenHierarchy
import LinearMatroid.SeedCharge
import LinearMatroid.PairBudget

/-! Replace the outside basis for rows separated by a common cut.
All sets may include the fixed contraction prefix. -/
namespace LinearMatroid.RowWindow
open Freeze LocalOrder HiddenHierarchy
variable {α : Type} (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
include xs full

/-- W is the selected ground, E the early prefix, L the early outside
labels, K its Y winners, F the outside X basis plus L, and H the outside
Y basis. Both projections have the same rank on every part of W. -/
theorem replace (W E L K F H : Mask α) (s : Nat)
    (kl : Sub K L) (le : Sub L E) (lf : Sub L F) (kh : Sub K H)
    (early : M.r E = M.r K + s)
    (essential : M.r (join F E) = M.r F + s)
    (span : M.r (join L W) ≤ M.r L + s)
    (whole : M.r (join F W) = M.r F + s)
    (other : M.r (join H W) = M.r H + s)
    (V : Mask α) (vw : Sub V W) :
    M.r (join F V) + M.r H = M.r (join H V) + M.r F := by
  have d := dr M xs full lf E
  rw [show join L E = E by funext x; exact propext ⟨fun h => h.elim (le x) id,Or.inr⟩] at d
  have m := mono M xs full kl
  have km := mono M xs full (show Sub (join K W) (join L W) from
    fun x h => h.imp_left (kl x))
  have kf : Sub K F := fun x h => lf x (kl x h)
  have low := dr M xs full kf W
  have a := SeedCharge.clean M K F xs full kf W V vw (by omega)
  have b := SeedCharge.clean M K H xs full kh W V vw (by omega)
  omega

omit xs full in
/-- The masked row scores use the same window marks, regardless of the
colouring. The scale is the number of coin strings. -/
theorem window (scale cost score miss : Nat) (pos : 0 < scale)
    (quarter : scale*miss ≤ 4*score)
    (test : score ≤ scale*cost) : miss ≤ 4*cost := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  omega

/-- Disjoint windows in a pass can spend each mark at most once. -/
inductive Pass : Nat → Nat → Prop
  | empty : Pass 0 0
  | add {w m v n} : Pass w m → n ≤ 4*v → Pass (w+v) (m+n)

omit xs full in
theorem charge {w m : Nat} (h : Pass w m) : m ≤ 4*w := by
  induction h <;> omega

omit xs full in
theorem total {k : Nat} (passes : List (Nat × Nat))
    (valid : ∀ p ∈ passes, Pass p.1 p.2 ∧ p.1 ≤ k) :
    (passes.map Prod.snd).sum ≤ passes.length * (4*k) := by
  induction passes with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h,b⟩ := valid p (by simp)
    have := charge h
    have := ih (fun q hq => valid q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul]
    omega

end LinearMatroid.RowWindow

namespace LinearMatroid.RowWindow
open Freeze LocalOrder HiddenHierarchy PairBudget
variable {α : Type}

/-- Even with u early X and v late Y, the outside early winners
leave at most u+v excess rank on the selected ground. -/
theorem excess (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (W E L K F : Mask α) (s u v : Nat)
    (kl : Sub K L) (le : Sub L E)
    (early : M.r E + v = M.r K + s)
    (essential : M.r F + s ≤ M.r (join F E) + v)
    (leak : M.r (join F L) ≤ M.r F + u)
    (span : M.r (join L W) ≤ M.r L + s + v) :
    M.r (join K W) ≤ M.r K + s + u + v := by
  have d := dr M xs full (show Sub L (join F L) from fun _ => Or.inr) E
  rw [show join L E = E by funext x; exact propext ⟨fun h => h.elim (le x) id,Or.inr⟩,
      show join (join F L) E = join F E by
        funext x; have := le x; simp only [join]; grind] at d
  have := mono M xs full (show Sub (join K W) (join L W) from
    fun x h => h.imp_left (kl x))
  omega

/-- Transfer any scan of W from outside X to outside Y. -/
theorem transfer (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (F K H : Mask α) (s u v : Nat) (l : List α)
    (kh : Sub K H)
    (leak : M.r (join F K) ≤ M.r F + u)
    (cap : M.r (pool K allItems l) ≤ M.r K + s + u + v)
    (basis : M.r (pool H allItems l) = M.r H + s) :
    diff M F H l ≤ 2*u + v := by
  have first := marks M F (join F K) (fun _ => Or.inl) l
  have second := marks M K H kh l
  have f := LocalOrder.total M F allItems l
  have fk := LocalOrder.total M (join F K) allItems l
  have k := LocalOrder.total M K allItems l
  have h := LocalOrder.total M H allItems l
  have sub : Sub (pool F allItems l) (pool (join F K) allItems l) :=
    fun _ e => e.imp_left Or.inl
  have le : M.r (pool F allItems l) ≤ M.r (pool (join F K) allItems l) := by
    exact mono M xs full sub
  have tri (t : List α) :
      diff M F H t ≤ diff M F (join F K) t + diff M K H t := by
    induction t with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      have inc (a : pick M (join F K) allItems x t) : pick M K allItems x t :=
        ⟨trivial,Rank.smaller (fun _ e => e.imp_left Or.inr) a.2⟩
      simp only [diff,tally] at ih ⊢
      grind
  have := tri l
  omega

end LinearMatroid.RowWindow

namespace LinearMatroid.RowWindow
theorem noisy (scale marks score miss u v : Nat) (pos : 0 < scale)
    (quarter : scale*(miss-(u+v)) ≤ 4*score)
    (cap : score ≤ scale*(marks+3*u+2*v)) :
    miss ≤ 4*marks+13*u+9*v := by
  have := window scale _ _ _ pos quarter cap
  omega
end LinearMatroid.RowWindow
