import LinearMatroid.PacketClocks

/-! A large star whose centre is the last neighbour of all its columns.
The entire star breaks into singleton packets at the centre's time. -/
namespace LinearMatroid.PacketDates
open PacketClocks
variable {R C : Type} {E : R → C → Prop} {w : R → Nat}
    {small : (C → Prop) → Prop} {time : C → Nat}

theorem isolated {y : C} {s : Nat} (last : ∀ x, E x y → w x ≤ s)
    {z : C} (walk : Link E w s y z) : z = y := by
  induction walk with
  | refl => rfl
  | step _ a _ late ih =>
    subst_vars
    have := last _ a
    omega

theorem release (h : Clock E w small time)
    (alone : ∀ v, small (fun z => z = v)) {p : R} {y : C}
    (large : ¬small (E p)) (hit : E p y)
    (last : ∀ x, E x y → w x ≤ w p) :
    time y = w p ∧ ∀ z, Link E w (time y) y z → z = y := by
  have upper := h.first y (w p) (h.down _ _ (fun _ e => isolated last e) (alone y))
  have lower : w p ≤ time y := by
    apply Nat.le_of_not_lt
    intro lt
    exact large (h.down _ _ (fun _ e => .step (.refl _) hit e lt) (h.ready y))
  have eq : time y = w p := by omega
  exact ⟨eq, fun z e => isolated last (eq ▸ e)⟩

theorem early (h : Clock E w small time)
    (alone : ∀ v, small (fun z => z = v)) {p : R} {y : C}
    (pos : 0 < w p) (last : ∀ x, E x y → w x < w p) : time y < w p := by
  have bound : ∀ x, E x y → w x ≤ w p - 1 := fun x e => by
    have := last x e
    omega
  have := h.first y (w p - 1) (h.down _ _ (fun _ e => isolated bound e) (alone y))
  omega

/-- The selector coordinate cancels from the private difference, and
the date column sees the path coordinates exactly in the switched state. -/
theorem switch (a z path : Bool) :
    ((a ^^ z ^^ path) ^^ z ^^ path = a) ∧
    ((a ^^ z ^^ path) ^^ path = a ^^ z) := by
  cases a <;> cases z <;> cases path <;> decide

theorem threshold (core inherited h cap : Nat) (small : inherited ≤ h)
    (room : core + h ≤ cap) :
    core + inherited ≤ cap ∧ cap < core + inherited + (cap - core + 1) + 1 := by
  omega

/-- One bit in each of two row masks changes at the same single step. -/
def changed (d i : Nat) : Nat := if i < d ∧ d ≤ i+1 then 2 else 0

theorem changes (d m : Nat) :
    ((List.range m).map (changed d)).sum = if 0 < d ∧ d ≤ m then 2 else 0 := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_singleton,List.sum_singleton,changed]
    (repeat' split) <;> omega

end LinearMatroid.PacketDates
