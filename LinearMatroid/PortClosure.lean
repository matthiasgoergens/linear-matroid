import Std

/-! Projection of tight-set implications through hidden ports.
See PORT_CLOSURE.md. -/
namespace LinearMatroid.PortClosure

variable {V : Type} (arc : V → V → Prop)

inductive Path : V → V → Prop where
  | refl (x) : Path x x
  | cons {x y z} : arc x y → Path y z → Path x z

def Closed (s : V → Prop) : Prop :=
  ∀ x y, arc x y → s y → s x

theorem back {x y : V} (p : Path arc x y) {s : V → Prop}
    (c : Closed arc s) (h : s y) : s x := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact c _ _ e (ih h)

/-- Eliminating auxiliary variables turns implication arcs into reachability. -/
theorem project (visible selected : V → Prop) :
    (∃ s, Closed arc s ∧ ∀ x, visible x → (s x ↔ selected x)) ↔
    ∀ x y, visible x → visible y → Path arc x y → selected y → selected x := by
  constructor
  · rintro ⟨s,c,eq⟩ x y vx vy p sy
    exact (eq x vx).mp (back arc p c ((eq y vy).mpr sy))
  · intro h
    refine ⟨fun x => ∃ y, visible y ∧ Path arc x y ∧ selected y, ?_, ?_⟩
    · rintro x z e ⟨y,vy,p,hy⟩
      exact ⟨y,vy,.cons e p,hy⟩
    · intro x vx
      constructor
      · rintro ⟨y,vy,p,hy⟩
        exact h x y vx vy p hy
      · exact fun hx => ⟨x,vx,.refl x,hx⟩

/-- Tight-set characterization of exchange transported through projection.
For a winner x and loser y, exchange means there is no tight set
containing y but omitting x. -/
theorem exchange (visible : V → Prop) (tight : (V → Prop) → Prop)
    (lift : ∀ t, tight t ↔ ∃ s, Closed arc s ∧ ∀ z, visible z → (s z ↔ t z))
    {x y : V} (vx : visible x) (vy : visible y) :
    (∀ t, tight t → t y → t x) ↔ Path arc x y := by
  constructor
  · intro imp
    let t := fun z => Path arc z y
    have ht : tight t := (lift t).mpr ⟨t, fun _ _ e p => .cons e p, fun _ _ => Iff.rfl⟩
    exact imp t ht (.refl y)
  · intro p t ht
    exact (project arc visible t).mp ((lift t).mp ht) x y vx vy p

open Classical in
noncomputable def stamp (visible : V → Prop) (w : V → Nat) (z : V) : List V → Nat
  | [] => 0
  | x :: xs => max (if visible x ∧ Path arc x z then w x else 0)
      (stamp visible w z xs)

/-- Largest visible predecessor time, with zero as the default. -/
theorem price (visible : V → Prop) (w : V → Nat) (xs : List V)
    (all : ∀ x, visible x → x ∈ xs) :
    (∀ x y, visible x → visible y → Path arc x y → w x ≤ w y) ↔
    ∃ time : V → Nat, (∀ x, visible x → time x = w x) ∧
      ∀ x y, arc x y → time x ≤ time y := by
  constructor
  · intro h
    have bound (z : V) (i : Nat) (ys : List V) :
        stamp arc visible w z ys ≤ i ↔
        ∀ x ∈ ys, visible x → Path arc x z → w x ≤ i := by
      induction ys with
      | nil => simp [stamp]
      | cons a t ih =>
        rw [stamp, Nat.max_le, ih, List.forall_mem_cons]
        split <;> grind
    refine ⟨fun z => stamp arc visible w z xs, ?_, ?_⟩
    · intro x vx
      exact Nat.le_antisymm ((bound x _ xs).mpr (fun y _ vy => h y x vy vx))
        ((bound x _ xs).mp (Nat.le_refl _) x (all x vx) vx (.refl x))
    · intro x y e
      apply (bound x _ xs).mpr
      intro z hz vz p
      have append : Path arc z y := by
        clear hz vz
        induction p with
        | refl => exact .cons e (.refl _)
        | cons a _ ih => exact .cons a (ih e)
      exact (bound y _ xs).mp (Nat.le_refl _) z hz vz append
  · rintro ⟨time,eq,mono⟩ x y vx vy p
    rw [← eq x vx, ← eq y vy]
    clear vx vy
    induction p with
    | refl => exact Nat.le_refl _
    | cons e _ ih => exact Nat.le_trans (mono _ _ e) ih
end LinearMatroid.PortClosure
