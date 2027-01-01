import Std

/-! Local inversion matchings through a quotient and the finite
schedule for the composition theorem. -/
namespace LinearMatroid.FrameRoutes

open Classical
noncomputable section
variable {α : Type}

/-- Partial injection between directed differences; good arcs
include the required public proximity and the two order directions. -/
structure Pairing (G H : α → Prop) (good : α → α → Prop) where
  f : α → α
  works : ∀ x, G x → ¬ H x → H (f x) ∧ ¬ G (f x) ∧ good x (f x)
  inj : ∀ x y, G x → ¬ H x → G y → ¬ H y → f x = f y → x = y

/-- Each lost original source pays with a distinct dropped G member.
The target-side loss never has to be charged separately. -/
theorem lift (G H A B : α → Prop)
    (bh : ∀ x, B x → H x) (good : α → α → Prop) (p : Pairing A B good) :
    ∃ f : α → α, (∀ x, G x → ¬ H x →
      (H (f x) ∧ ¬ G (f x) ∧ good x (f x)) ∨ (G (f x) ∧ ¬ A (f x))) ∧
      (∀ x y, G x → ¬ H x → G y → ¬ H y → f x = f y → x = y) := by
  refine ⟨fun x => if A x then p.f x else x, ?_, ?_⟩
  · intro x gx hx
    by_cases a : A x
    · have h := p.works x a (fun b => hx (bh _ b))
      simp only [ite_eq_left a]
      by_cases g : G (p.f x)
      · exact Or.inr ⟨g,h.2.1⟩
      · exact Or.inl ⟨bh _ h.1,g,h.2.2⟩
    · simp [a,gx]
  · intro x y gx hx gy hy e
    have bx : ¬ B x := fun b => hx (bh _ b)
    have by' : ¬ B y := fun b => hy (bh _ b)
    by_cases ax : A x <;> by_cases ay : A y <;> simp [ax,ay] at e
    · exact p.inj x y ax bx ay by' e
    · exact False.elim (by' (e ▸ (p.works x ax bx).1))
    · exact False.elim (bx (e.symm ▸ (p.works y ay by').1))
    · exact e

/-- Vertices at a common residue of depth are removed.
Every surviving chain of consecutive depths spans less than T. -/
theorem depthGap (T a b r : Nat) (pos : 0 < T) (res : r < T)
    (avoid : ∀ i, a ≤ i → i ≤ b → i % T ≠ r) : b < a+T := by
  have h := Nat.mod_add_div a T
  have z := Nat.mod_lt a pos
  by_cases e : a%T ≤ r
  · have eq : (r + T*(a/T))%T = r := by simp [Nat.mod_eq_of_lt res]
    apply Classical.byContradiction
    intro fail
    exact avoid _ (by omega) (by omega) eq
  · have eq : (r + T*(a/T+1))%T = r := by simp [Nat.mod_eq_of_lt res]
    rw [Nat.mul_add,Nat.mul_one] at eq
    apply Classical.byContradiction
    intro fail
    exact avoid _ (by omega) (by omega) eq

/-- A call costs proportional to p^(-4). At depth d take
p = 2^(-2-ceil((D-d)/2)). -/
def drop (D d : Nat) := (D-d+1)/2

theorem fee (D d : Nat) (h : d < D) :
    2*d + 4*(2+drop D d) ≤ 2*D+10 := by unfold drop; omega

theorem terminal (D : Nat) :
    D*D ≤ 4*((List.range D).map (drop D)).sum := by
  have aux (k : Nat) (le : k ≤ D) :
      2*D*k ≤ 4*((List.range k).map (drop D)).sum + k*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      have hd : 2*D ≤ 4*drop D k + 2*k := by unfold drop; omega
      grind
  specialize aux D (by omega)
  grind
end
end LinearMatroid.FrameRoutes
