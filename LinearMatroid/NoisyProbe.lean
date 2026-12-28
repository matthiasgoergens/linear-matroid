import LinearMatroid.Posterior

/-! Signed simulation of adaptive membership tests through a binary channel. -/
namespace LinearMatroid.NoisyProbe
variable {α : Type}
abbrev Bits (α : Type) := α → Bool
abbrev Score (α : Type) := Bits α → Rat

/-- A bounded test, with a budget and the set of labels still available.
Padding a leaf costs no extra probes. -/
inductive Test (α : Type) : Nat → (α → Prop) → Type where
  | done {m S} (v : Rat) (lo : -1 ≤ v) (hi : v ≤ 1) : Test α m S
  | ask {m S} (i : α) (ok : S i)
      (child : Bool → Test α m (fun j => S j ∧ j ≠ i)) : Test α (m+1) S

variable {m : Nat} {S : α → Prop}

def run : {m : Nat} → {S : α → Prop} → Test α m S → Score α
  | _, _, .done v _ _, _ => v
  | _, _, .ask i _ c, x => run (c (x i)) x

/-- Multiply the inverse by (1-2p)^m to keep its norm at most one. -/
def sim (p : Rat) : {m : Nat} → {S : α → Prop} → Test α m S → Score α
  | _, _, .done (m := k) v _ _, _ => (1-2*p)^k * v
  | _, _, .ask i _ c, z => (1-p)*sim p (c (z i)) z - p*sim p (c (!(z i))) z

theorem localSim (p : Rat) (t : Test α m S) (x y : Bits α)
    (same : ∀ j, S j → x j = y j) : sim p t x = sim p t y := by
  induction t with
  | done => rfl
  | ask i ok c ih =>
    have h := fun b => ih b (fun j hj => same j hj.1)
    simp only [sim, same i ok, h]

theorem bounded (p : Rat) (lo : 0 ≤ p) (hi : 2*p ≤ 1)
    (t : Test α m S) (z : Bits α) : -1 ≤ sim p t z ∧ sim p t z ≤ 1 := by
  have step (a b : Rat) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
      -1 ≤ (1-p)*a - p*b ∧ (1-p)*a - p*b ≤ 1 := by
    have h : 0 ≤ 1-p := by grind
    have := Rat.mul_nonneg h (show 0 ≤ a+1 by grind)
    have := Rat.mul_nonneg h (show 0 ≤ 1-a by grind)
    have := Rat.mul_nonneg lo (show 0 ≤ b+1 by grind)
    have := Rat.mul_nonneg lo (show 0 ≤ 1-b by grind)
    grind
  induction t with
  | @done k _ v l u =>
    simp only [sim]
    induction k with
    | zero => simpa using And.intro l u
    | succ k ih =>
      rw [Rat.pow_succ]
      have := step _ _ ih ih
      grind
  | ask i _ c ih => exact step _ _ (ih _) (ih _)

/-- The product noise law is used only via constants and conditioning
on a single noisy bit independently of functions ignoring that bit. -/
structure Channel (p : Rat) (x : Bits α) where
  avg : Score α → Rat
  const : ∀ v, avg (fun _ => v) = v
  split : ∀ (i : α) (f : Bool → Score α),
    (∀ b z w, (∀ j, j ≠ i → z j = w j) → f b z = f b w) →
    avg (fun z => (1-p)*f (z i) z - p*f (!(z i)) z) =
      (1-p)*((1-p)*avg (f (x i)) - p*avg (f (!(x i)))) +
      p*((1-p)*avg (f (!(x i))) - p*avg (f (x i)))

theorem unbiased {p : Rat} {x : Bits α} (D : Channel p x) (t : Test α m S) :
    D.avg (sim p t) = (1-2*p)^m * run t x := by
  induction t with
  | done v _ _ => exact D.const _
  | @ask k A i ok c ih =>
    have h := D.split i (fun b => sim p (c b))
      (fun b z w hw => localSim p _ z w (fun j hj => hw j hj.2))
    simp only [ih] at h
    rw [Rat.pow_succ, run]
    change D.avg (fun z => (1-p)*sim p (c (z i)) z - p*sim p (c (!(z i))) z) = _
    rw [h]
    grind

end LinearMatroid.NoisyProbe
