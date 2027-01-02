import Std

/-! Several one-column extensions of the same projected optimum.
The matching for each extension is free to use different partners. -/
namespace LinearMatroid.ProjectionFan
open Classical
noncomputable section
variable {α : Type}

def mass (l : List α) (f : α → Nat) := (l.map f).sum

theorem mono (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    have := h x (by simp)
    specialize ih (fun y m => h y (by simp [m]))
    simp [mass] at *
    omega

theorem add (l : List α) (f g : α → Nat) :
    mass l (fun x => f x + g x) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [mass] at *; omega

theorem constMass (l : List α) (n : Nat) : mass l (fun _ => n) = n*l.length := by
  induction l with
  | nil => simp [mass]
  | cons x l ih => simp [mass,Nat.mul_succ] at *; omega

theorem swap (l r : List α) (e : α → α → Nat) :
    mass l (fun x => mass r (e x)) = mass r (fun y => mass l (fun x => e x y)) := by
  induction l with
  | nil => simp [mass,show (r.map fun _ => (0:Nat)).sum = 0 by simpa [mass] using constMass r 0]
  | cons x l ih =>
    have eq (f : α → Nat) : mass (x::l) f = f x + mass l f := by simp [mass]
    simp only [eq, add, ih]

def deg (r : List α) (E : α → α → Prop) (c : α) :=
  mass r fun x => if E c x then 1 else 0

theorem one (r : List α) (E : α → α → Prop) (c a : α)
    (ha : a ∈ r) (e : E c a) : 1 ≤ deg r E c := by
  induction r with
  | nil => simp at ha
  | cons x r ih =>
    simp [deg,mass] at *
    grind

theorem two (r : List α) (E : α → α → Prop) (c a b : α)
    (ha : a ∈ r) (hb : b ∈ r) (ne : a ≠ b) (e : E c a) (f : E c b) :
    2 ≤ deg r E c := by
  induction r with
  | nil => simp at ha
  | cons x r ih =>
    have := one r E c a
    have := one r E c b
    simp [deg,mass] at *
    grind

/-- A new edge cannot end at an unchanged old partner. -/
theorem endpoint (C D S : List α) (old new : α → α) (c : α)
    (rangeNew : new c ∈ S ∨ ∃ d ∈ C, old d = new c)
    (changed : ∀ d ∈ C, new d ≠ old d → d ∈ D)
    (inj : ∀ d ∈ C, new d = new c → d = c)
    (fresh : c ∈ C → new c ≠ old c) :
    new c ∈ D.map old ++ S := by
  rcases rangeNew with h|⟨d,hd,eq⟩
  · simp [h]
  have diff : new d ≠ old d := by
    intro same
    have := inj d hd (same.trans eq)
    subst d
    exact fresh hd same
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d, changed d hd diff, eq⟩))

/-- D contains the old columns rematched in at least one extension,
Y the fresh columns, S the set of distinct new targets. -/
theorem fan (D Y S : List α) (old : α → α) (E : α → α → Prop)
    (prior : ∀ d ∈ D, E d (old d))
    (again : ∀ d ∈ D, ∃ x ∈ D.map old ++ S, x ≠ old d ∧ E d x)
    (fresh : ∀ y ∈ Y, ∃ x ∈ D.map old ++ S, E y x) :
    Y.length ≤ 2*S.length +
      mass (D.map old ++ S) (fun x => deg (D++Y) (fun y z => E z y) x - 2) := by
  let R := D.map old ++ S
  have a : mass D (fun _ => 2) ≤ mass D (deg R E) := by
    apply mono
    intro d hd
    obtain ⟨x,hx,diff,h⟩ := again d hd
    exact two R E d x (old d) hx (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨d,hd,rfl⟩))) diff h (prior d hd)
  have b : mass Y (fun _ => 1) ≤ mass Y (deg R E) := by
    apply mono
    intro y hy
    obtain ⟨x,hx,h⟩ := fresh y hy
    exact one R E y x hx h
  let g := deg (D++Y) (fun y z => E z y)
  have upper : mass R g ≤ mass R (fun x => 2 + (g x - 2)) := by
    apply mono; intro x _; omega
  have eq : mass D (deg R E) + mass Y (deg R E) = mass R g := by
    have s := swap (D++Y) R (fun c x => if E c x then 1 else 0)
    change mass (D++Y) (deg R E) = mass R g at s
    exact (show mass D (deg R E) + mass Y (deg R E) = mass (D++Y) (deg R E) by simp [mass]).trans s
  rw [add, constMass] at upper
  rw [constMass] at a b
  have size : R.length = D.length + S.length := by simp [R]
  change Y.length ≤ 2*S.length + mass R (fun x => g x - 2)
  omega

theorem decay (m : Nat → Nat) (E : Nat)
    (step : ∀ i, 2*m (i+1) ≤ m i + E) (t : Nat) :
    2^t * (m t - E) ≤ m 0 := by
  induction t with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    have := step i
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show 2*(m (i+1)-E) ≤ m i-E by omega)) ih
end
end LinearMatroid.ProjectionFan
