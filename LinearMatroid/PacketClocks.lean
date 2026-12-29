import LinearMatroid.TerminalStars

/-! Columns connected via winners strictly later than a clock.
Smallness may be any downward closed family. -/
namespace LinearMatroid.PacketClocks
variable {R C : Type} (E : R → C → Prop) (w : R → Nat)

inductive Link (t : Nat) : C → C → Prop
  | refl (y) : Link t y y
  | step {y u v x} : Link t y u → E x u → E x v → t < w x → Link t y v

variable {E w} {t s : Nat} {y z u : C}

theorem chain (a : Link E w t y z) (b : Link E w t z u) : Link E w t y u := by
  induction b with
  | refl => exact a
  | step _ l r late ih => exact .step ih l r late

theorem reverse (a : Link E w t y z) : Link E w t z y := by
  induction a with
  | refl => exact .refl _
  | step _ l r late ih => exact chain (.step (.refl _) r l late) ih

theorem earlier (a : Link E w t y z) (h : s ≤ t) : Link E w s y z := by
  induction a with
  | refl => exact .refl _
  | step _ l r late ih => exact .step ih l r (by omega)

variable (E w) (small : (C → Prop) → Prop) (time : C → Nat)
structure Clock : Prop where
  down : ∀ A B : C → Prop, (∀ v, A v → B v) → small B → small A
  ready : ∀ v, small (Link E w (time v) v)
  first : ∀ v j, small (Link E w j v) → time v ≤ j

variable {E w small time} (h : Clock E w small time)
include h

theorem same (a : Link E w (time y) y z) : time z = time y := by
  have b := h.first z (time y)
    (h.down _ _ (fun _ hz => chain a hz) (h.ready y))
  exact Nat.le_antisymm b (h.first y (time z)
    (h.down _ _ (fun _ hy => chain (earlier (reverse a) b) hy) (h.ready z)))

/-- Every new packet touches the row that released it. -/
theorem contact (pos : 0 < time y) :
    ∃ x v, w x = time y ∧ E x v ∧ Link E w (time y) y v := by
  apply Classical.byContradiction
  intro no
  have inc (v) (p : Link E w (time y - 1) y v) : Link E w (time y) y v := by
    induction p with
    | refl => exact .refl _
    | @step b c x _ l r late ih =>
      have ne : w x ≠ time y := fun eq => no ⟨x,b,eq,l,ih⟩
      exact .step ih l r (by omega)
  have := h.first y _ (h.down _ _ inc (h.ready y))
  omega

theorem truthful (cost : C → Nat) (y : C) (pos : 0 < cost y)
    (ok : ∀ x, E x y → w x < cost y) : time y < cost y := by
  by_cases early : time y = 0
  · omega
  obtain ⟨x,v,hit,e,l⟩ := contact h (show 0 < time y by omega)
  have incident (b : C) (q : Link E w (time y) v b) :
      ∃ r, E r b ∧ time y ≤ w r := by
    cases q with
    | refl => exact ⟨x,e,Nat.le_of_eq hit.symm⟩
    | step _ _ r late => exact ⟨_,r,Nat.le_of_lt late⟩
  obtain ⟨r,er,b⟩ := incident y (reverse l)
  exact Nat.lt_of_le_of_lt b (ok r er)

theorem terminal (U : C → Prop) (size : small U) (mem : U y)
    (boundary : ∀ x a b, E x a → E x b → U a → ¬ U b → w x ≤ t) :
    time y ≤ t ∧ ∀ v, Link E w t y v → U v := by
  have inc (v) (l : Link E w t y v) : U v := by
    induction l with
    | refl => exact mem
    | @step a b x _ p q late ih =>
      exact Classical.byContradiction fun no =>
        (Nat.not_le_of_gt late) (boundary x a b p q ih no)
  exact ⟨h.first y t (h.down _ _ inc size),inc⟩

theorem lower {p : R} (used : 0 < time z) (eq : time z = w p)
    (inj : ∀ x, w x = w p → x = p) (a : E p y) : w p ≤ time y := by
  obtain ⟨x,v,hit,e,l⟩ := contact h used
  have hx := inj x (hit.trans eq)
  subst x
  apply Nat.le_of_not_gt
  intro lt
  have := same h (Link.step (.refl y) a e lt)
  have := same h l
  omega

variable {p : R} (used : 0 < time z) (eq : time z = w p)
    (inj : ∀ x, w x = w p → x = p) (id key : C → Nat)
    (maximum : ∀ a, time a = time z →
      (∀ b, Link E w (time a) a b → E p b → id b ≤ key a) ∧
      ∃ b, Link E w (time a) a b ∧ E p b ∧ id b = key a)

include used eq inj maximum

theorem unmarked (inside : TerminalStars.first time key y z)
    (touch : E p y) : id y ≤ key z := by
  have b := lower h used eq inj touch
  unfold TerminalStars.first at inside
  have m := (maximum y (by omega)).1 y (.refl _) touch
  omega

omit used inj in
/-- y is an endpoint of a crossing from the last sender.
The decoded mark may be on a different column v in its component. -/
theorem marked (U : C → Prop) (size : small U) (mem : U y)
    (boundary : ∀ x a b, E x a → E x b → U a → ¬ U b → w x ≤ time z)
    (after : time z < time y ∨ (time z = time y ∧ key z < key y)) :
    ∃ v, U v ∧ E p v ∧ key z < id v := by
  obtain ⟨b,inc⟩ := terminal h U size mem boundary
  have sameTime : time y = time z := by omega
  obtain ⟨v,l,e,r⟩ := (maximum y sameTime).2
  rw [sameTime] at l
  exact ⟨v,inc v l,e,by omega⟩

omit used eq inj maximum in
theorem crossing {x : R} (a : E x u) (b : E x y)
    (different : ¬ Link E w (time u) u y) (early : time u ≤ t)
    (late : t ≤ time y) (cost : C → Nat) (pos : 0 < cost y)
    (ok : ∀ r, E r y → w r < cost y) : w x ≤ t ∧ t < cost y := by
  have := truthful h cost y pos ok
  have le : w x ≤ time u := Nat.le_of_not_gt fun lt =>
    different (.step (.refl u) a b lt)
  omega

end LinearMatroid.PacketClocks
