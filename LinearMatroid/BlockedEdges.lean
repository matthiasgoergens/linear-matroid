import LinearMatroid.SampleFibre

/-! Counting conflicts after withdrawals. An available neighbour has no
selected neighbours of its own, even if it is itself selected. -/
namespace LinearMatroid.BlockedEdges
open SampleFibre Classical
noncomputable section
variable {α : Type}

def blocks (R : α → α → Prop) (Z : Mask α) (u : α) : Mask α :=
  fun x => R u x ∧ Z x

def clearAt (R : α → α → Prop) (Z : Mask α) (u : α) : Mask α :=
  fun x => Z x ∧ ¬ R u x

def options (R : α → α → Prop) (Z : Mask α) (u : α) : Mask α :=
  fun x => R u x ∧ ∀ y, Z y → ¬ R x y

def size (xs : List α) (P : Mask α) := (xs.filter fun x => decide (P x)).length

theorem mono (xs : List α) {P Q : Mask α} (s : Sub P Q) : size xs P ≤ size xs Q := by
  unfold size
  induction xs with
  | nil => simp
  | cons a t ih =>
    have := s a
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> grind

/-- Clear the end u of an oriented edge. The record (v, new mask, u,
removed subset) determines the source. The removed subset is drawn
from at most the new number of options at v. -/
theorem encode (R : α → α → Prop) (sym : ∀ a b, R a b → R b a)
    (side : α → Bool) (cross : ∀ a b, R a b → side a ≠ side b)
    (xs : List α) (Z : Mask α) (ind : stable R Z) (u v : α) (edge : R u v)
    (orient : size xs (options R Z u) ≤ size xs (options R Z v)) :
    let Y := clearAt R Z u
    let T := blocks R Z u
    stable R Y ∧ options R Y v u ∧ blocks R Y v = blocks R Z v ∧
    Sub T (options R Y u) ∧ size xs (options R Y u) ≤ size xs (options R Y v) ∧
    (fun x => Y x ∨ T x) = Z ∧ (∀ x, Y x → ¬ T x) := by
  intro Y T
  have same : options R Y u = options R Z u := by
    funext x
    unfold options Y clearAt
    apply propext
    constructor
    · rintro ⟨a,h⟩
      refine ⟨a,fun y hy xy => h y ⟨hy,?_⟩ xy⟩
      have := cross u x a
      have := cross x y xy
      intro uy
      have := cross u y uy
      cases hu : side u <;> cases hx : side x <;> grind
    · exact fun h => ⟨h.1,fun y hy => h.2 y hy.1⟩
  refine ⟨fun a ha b hb => ind a ha.1 b hb.1,
    ⟨sym u v edge,fun y hy => hy.2⟩,?_,?_,?_,?_,?_⟩
  · funext x
    have := cross u v edge
    unfold blocks Y clearAt
    have := cross u x
    have := cross v x
    cases hu : side u <;> cases hv : side v <;> grind
  · exact fun x h => ⟨h.1,fun y hy => ind x h.2 y hy.1⟩
  · rw [same]
    exact Nat.le_trans orient (mono xs (fun x h => ⟨h.1,fun y hy => h.2 y hy.1⟩))
  · funext x
    unfold Y T blocks clearAt
    grind
  · exact fun _ h t => h.2 t.1

/-- Uniform geometric bound for the expected charge at one head. -/
theorem charge (r : Rat) (lo : 0 ≤ r) (hi : r < 1) (n : Nat) :
    (1-r) * (n : Rat) * r^n + r^n ≤ 1 := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    have a : 0 ≤ r^n := by
      clear ih
      induction n with
      | zero => simp <;> grind
      | succ m h => rw [Rat.pow_succ]; exact Rat.mul_nonneg h lo
    have d : 0 ≤ (1-r)*(1-r)*(n : Rat)*r^n :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind))
        Rat.natCast_nonneg) a
    rw [Rat.pow_succ,show (↑(n+1):Rat) = (n:Rat)+1 by grind]
    have g : 0 ≤ (1-r)*(1-r)*r^n := Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) a
    grind

end
end LinearMatroid.BlockedEdges
