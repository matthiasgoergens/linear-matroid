import LinearMatroid.CrossRelease

/-! Local witnesses and two successive restrictions of a projection. -/
namespace LinearMatroid.CrossRelease
open Classical LocalOrder SharedSample
noncomputable section
variable {α : Type}

theorem meetSubset (rows : List α) (u v : Word) :
    ∀ y ∈ meet rows u v, part rows v true y := by
  induction rows generalizing u v with
  | nil => simp [meet]
  | cons r rs ih =>
    cases u with
    | nil => simp [meet]
    | cons b bs =>
      cases v with
      | nil => simp [meet]
      | cons c cs =>
        have h := ih bs cs
        cases b <;> cases c <;> simp [meet,part] <;> grind

def localMiss (M : Rank α) (B : Mask α) (x : α) (tail rows : List α)
    (train : Word → Mask α) (u : Word) :=
  wins M B x tail (part rows u true) ∧
    ∀ J : List α, J.length ≤ 2 → (∀ y ∈ J, part rows u true y) →
      ¬ wins M B x tail (fun y => train u y ∨ y ∈ J)

/-- The witness needed against v uses only test rows of v. -/
theorem localIntersect (M : Rank α) (B : Mask α) (x : α) (tail rows : List α)
    (train : Word → Mask α) (extra : ∀ u, Sub (part rows u false) (train u))
    (u v : Word) (hu : u.length = rows.length) (hv : v.length = rows.length)
    (a : localMiss M B x tail rows train u) (b : localMiss M B x tail rows train v) :
    3 ≤ common u v := by
  obtain ⟨e,h⟩ := shared rows u v hu hv
  apply Nat.le_of_not_gt
  intro bad
  apply b.2 (meet rows u v) (by omega) (meetSubset rows u v)
  exact mono M B x tail (fun y p => Or.imp_left (extra v y) (h y p)) a.1

theorem localCube (M : Rank α) (B : Mask α) (x : α) (tail rows : List α)
    (train : Word → Mask α) (extra : ∀ u, Sub (part rows u false) (train u))
    (w : Rat) (lo : 0 ≤ w) (hi : 3*w ≤ 1) :
    (1+w)^3 * mass w rows.length
      (fun u => if localMiss M B x tail rows train u then 1 else 0)
      ≤ w^3 * (1+w)^rows.length := by
  obtain ⟨l,f,b,r⟩ := eigen w lo hi
  apply biased w _ l _ lo b f r
  · intro u _; split <;> simp
  intro u v hu hv a c
  have h (z : Word) (p : (if localMiss M B x tail rows train z then (1 : Rat) else 0) ≠ 0) :
      localMiss M B x tail rows train z := by split at p <;> simp_all
  exact localIntersect M B x tail rows train extra u v hu hv (h u a) (h v c)

def restricted (M : Rank α) (B T U : Mask α) :=
  pick M (frozen B T) (fun y => active B T y ∧ U y)

theorem retain (M : Rank α) (B T U : Mask α) (x : α) (tail : List α)
    (h : wins M B x tail T) (mem : U x) : restricted M B T U x tail := by
  refine ⟨⟨h.1,mem⟩,Rank.smaller ?_ h.2⟩
  intro y a
  exact Or.imp_right (fun v => ⟨v.1,v.2.1⟩) a

/-- A true winner absent from the small solve must have missed every
local witness. C is the shared core and P includes the core restriction
winners plus all non-core nominees. -/
theorem compression (M : Rank α) (B C P : Mask α) (x : α) (tail rows : List α)
    (train : Word → Mask α) (u : Word)
    (core : restricted M B (part rows u true) C x tail → P x)
    (cover : ∀ J : List α, J.length ≤ 2 → (∀ y ∈ J, part rows u true y) →
      wins M B x tail (fun y => train u y ∨ y ∈ J) → C x ∨ P x)
    (h : wins M B x tail (part rows u true))
    (loss : ¬ restricted M B (part rows u true) P x tail) :
    localMiss M B x tail rows train u := by
  refine ⟨h,fun J len sub win => loss (retain M B _ P x tail h ?_)⟩
  exact (cover J len sub win).elim (fun c => core (retain M B _ C x tail h c)) id

end
end LinearMatroid.CrossRelease

namespace LinearMatroid.CrossRelease

/-- Clear expectations by a common denominator. D is the reciprocal
training rate, b the forest rate, f the count repair rate. -/
theorem projectionBudget (n q c k b f D m : Nat)
    (size : q ≤ n) (forest : b ≤ D) (repair : f ≤ D)
    (training : D*c = q) (cubeBound : m^2*k ≤ D^2*(2*q))
    (many : D^2*f ≤ m^2) (pos : 0 < D) :
    (n + f*c) + (b*c + q) + (n + f*k) ≤ 7*n := by
  have h₁ := Nat.mul_le_mul_right c forest
  have h₂ := Nat.mul_le_mul_right c repair
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right k many) cubeBound
  rw [Nat.mul_assoc] at h₃
  have h₄ := Nat.le_of_mul_le_mul_left h₃ (Nat.pow_pos pos)
  omega

end LinearMatroid.CrossRelease
