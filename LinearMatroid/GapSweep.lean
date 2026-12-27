import LinearMatroid.ReleaseRange

/-! Monotonicity and accounting for the adaptive sweep of cross-only releases. -/
namespace LinearMatroid.GapSweep
open Classical LocalOrder
noncomputable section
variable {α : Type}

/-- Cross-only optimum with deleted outsiders put back as automatic winners. -/
def flag (M : Rank α) (B A : Mask α) (x : α) (t : List α) :=
  (A x ∧ ¬ B x) ∨ pick M (fun y => B y ∧ ¬ A y) (fun y => B y ∨ ¬ A y) x t

theorem nested (M : Rank α) (B : Mask α) {A D : Mask α} (ad : Sub A D)
    (x : α) (t : List α) (h : flag M B A x t) : flag M B D x t := by
  rcases h with ⟨a,b⟩ | ⟨_,p⟩
  · exact .inl ⟨ad x a,b⟩
  by_cases u : B x ∨ ¬ D x
  · refine .inr ⟨u,Rank.smaller ?_ p⟩
    intro y v
    rcases v with ⟨b,d⟩ | ⟨m,w⟩
    · exact .inl ⟨b,fun a => d (ad y a)⟩
    exact .inr ⟨m,w.imp_right (fun d a => d (ad y a))⟩
  · exact .inl (by grind)

end

/-- A sampled width s buys a step s+1. During that step the width
can fall by at most one per gap. -/
theorem triangle (s : Nat) (w : Nat → Nat) (lip : ∀ j ≤ s, s ≤ w j + j) :
    (s+1)^2 ≤ 2 * (((List.range (s+1)).map (fun j => w j + 1)).sum) := by
  suffices h : ∀ m ≤ s+1, m*(2*s+3) ≤
      2 * (((List.range m).map (fun j => w j + 1)).sum) + m*m by
    have a := h (s+1) (by omega)
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
      Nat.mul_left_comm s 2] at *
    omega
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have a := ih (by omega)
    have b := lip m (by omega)
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
    omega

/-- Charge sampling fluctuations even on gaps that were never queried.
z is the coupled binomial count. -/
theorem charge (w s z : Nat) (hz : z ≤ s) :
    w^2 ≤ 32*(s+1)^2 + 2*(w - 4*z)^2 := by
  have a : w ≤ 4*(s+1) + (w-4*z) := by omega
  have h := Nat.mul_le_mul a a
  have sq (x y : Nat) : 2*x*y ≤ x*x+y*y := by
    rcases Nat.le_total x y with a|a
    · have h := Nat.mul_le_mul a (Nat.le_refl (y-x))
      rw [Nat.mul_sub,Nat.mul_sub] at h
      have := Nat.mul_le_mul_left x a
      have := Nat.mul_le_mul_right y a
      grind
    have h := Nat.mul_le_mul a (Nat.le_refl (x-y))
    rw [Nat.mul_sub,Nat.mul_sub] at h
    have := Nat.mul_le_mul_left y a
    have := Nat.mul_le_mul_right x a
    grind
  have b := sq (4*(s+1)) (w-4*z)
  grind

end LinearMatroid.GapSweep
