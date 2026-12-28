import LinearMatroid.DotCells

/-! Characterising exact fractional reservations by paths through two bases.
The projected slack is the minimum weighted sum of their rank deficits. -/
namespace LinearMatroid.ReservationPaths
open DotCells InversionMatch HiddenHierarchy Freeze
variable {α : Type} (M : Rank α) (p q : Order α)

def part (p : Order α) (U : Mask α) : Mask α := fun b => win M p b ∧ U b

def deficit (p : Order α) (U : Mask α) := M.r U - M.r (part M p U)

variable (xs : List α) (full : ∀ x, x ∈ xs)
include xs full in
theorem tight (U : Mask α) :
    deficit M p U = 0 ↔ ∀ x b, U x → fund M p x b → U b := by
  constructor
  · intro h x b hx hb
    apply Classical.byContradiction
    intro bad
    have inc := Rank.smaller (M := M) (A := part M p U)
      (fun y hy => ⟨hy.1,fun eq => bad (eq ▸ hy.2)⟩) hb.2
    have := mono M xs full (A := add x (part M p U)) (B := U)
      (fun y hy => hy.elim (fun eq => eq.symm ▸ hx) (fun a => a.2))
    unfold deficit at h
    omega
  · intro closed
    have grow (ys : List α) : M.r (join (part M p U) (seen U ys)) ≤ M.r (part M p U) := by
      induction ys with
      | nil => simp [show join (part M p U) (seen U []) = part M p U by
                      funext x; simp [join,seen]]
      | cons x t ih =>
        by_cases hx : U x
        · have sub : Sub (fund M p x) (join (part M p U) (seen U t)) :=
            fun b h => Or.inl ⟨h.1, closed x b hx h⟩
          have sp : M.r (add x (fund M p x)) ≤ M.r (fund M p x) :=
            (canonical xs full M p).span x
          have := M.diminish x _ _ sub
          rw [show join (part M p U) (seen U (x::t)) =
            add x (join (part M p U) (seen U t)) by
              funext y; simp [join,seen,add]; grind]
          omega
        · simpa only [show seen U (x::t) = seen U t by
                        funext y; simp [seen]; grind] using ih
    have := grow xs
    rw [show join (part M p U) (seen U xs) = U by
          funext x; simp [join,part,seen,full]] at this
    exact Nat.sub_eq_zero_of_le this

inductive Path (edge : α → α → Prop) : α → α → Prop
  | refl (x) : Path edge x x
  | step {b x y} : edge b x → Path edge x y → Path edge b y

def arc (b x : α) := fund M p x b ∨ fund M q x b

def extendsCut (E : Mask α) (price : α → Nat) (i : Nat) (U : Mask α) :=
  ∀ x, E x → (U x ↔ price x ≤ i)

def cost (a b : Nat) (U : Mask α) :=
  (a+1) * deficit M p U + (b+1) * deficit M q U

include xs full in
theorem cut (a b : Nat) (U : Mask α) :
    cost M p q a b U = 0 ↔ ∀ x y, arc M p q x y → U y → U x := by
  simp only [cost,Nat.add_eq_zero_iff,Nat.mul_eq_zero,Nat.succ_ne_zero,false_or,
    tight M p xs full,tight M q xs full,arc]
  grind

include xs full in
theorem projection (a b : Nat) (E : Mask α) (price : α → Nat) :
    (∀ i, ∃ U, extendsCut E price i U ∧ cost M p q a b U = 0) ↔
      ∀ x y, E x → E y → Path (arc M p q) x y → price x ≤ price y := by
  constructor
  · intro h x y hx hy path
    obtain ⟨U,ext,z⟩ := h (price y)
    have closed := (cut M p q xs full a b U).mp z
    have back {u v} (walk : Path (arc M p q) u v) (hv : U v) : U u := by
      induction walk with
      | refl => exact hv
      | step e _ ih => exact closed _ _ e (ih hv)
    exact (ext x hx).mp (back path ((ext y hy).mpr (Nat.le_refl _)))
  · intro ordered i
    let U := fun x => ∃ y, E y ∧ price y ≤ i ∧ Path (arc M p q) x y
    refine ⟨U,?_,(cut M p q xs full a b U).mpr ?_⟩
    · intro x hx
      exact ⟨fun ⟨y,hy,lt,w⟩ => Nat.le_trans (ordered x y hx hy w) lt,
        fun lt => ⟨x,hx,lt,.refl x⟩⟩
    · intro x y e
      exact fun ⟨z,hz,lt,w⟩ => ⟨z,hz,lt,.step e w⟩

open Classical in
noncomputable def lower (edge : α → α → Prop) (E : Mask α) (price : α → Nat)
    (x : α) (xs : List α) : Nat :=
  (xs.map fun y => if E y ∧ Path edge y x then price y else 0).foldl max 0

private theorem cap (l : List Nat) (k t : Nat) :
    l.foldl max k ≤ t ↔ k ≤ t ∧ ∀ v ∈ l, v ≤ t := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih => simp [ih]; grind

open Classical in
private theorem bound (edge : α → α → Prop) (E : Mask α) (price : α → Nat)
    (x : α) (t : Nat) :
    lower edge E price x xs ≤ t ↔ ∀ y ∈ xs, E y → Path edge y x → price y ≤ t := by
  simp only [lower,cap,List.forall_mem_map]
  grind

theorem follow {edge : α → α → Prop} {x y z : α}
    (p : Path edge x y) (e : edge y z) : Path edge x z := by
  induction p with
  | refl => exact .step e (.refl _)
  | step f _ ih => exact .step f (ih e)

include xs full in
theorem reprice (edge : α → α → Prop) (E : Mask α) (price : α → Nat) :
    (∀ x y, E x → E y → Path edge x y → price x ≤ price y) ↔
      ∃ v : α → Nat, (∀ x, E x → v x = price x) ∧
        (∀ x y, edge x y → v x ≤ v y) := by
  constructor
  · intro ord
    let v := fun x => lower edge E price x xs
    have below (x : α) := (bound xs edge E price x (v x)).mp (Nat.le_refl _)
    refine ⟨v,?_,?_⟩
    · intro x hx
      exact Nat.le_antisymm ((bound xs edge E price x _).mpr
        (fun y _ hy path => ord y x hy hx path)) (below x x (full x) hx (.refl x))
    · intro x y e
      exact (bound xs edge E price x _).mpr fun u hu eu path =>
        below y u hu eu (follow path e)
  · rintro ⟨v,keep,along⟩ x y hx hy path
    rw [← keep x hx,← keep y hy]
    clear hx hy
    induction path with
    | refl => exact Nat.le_refl _
    | step e _ ih => exact Nat.le_trans (along _ _ e) ih

/-- Releasing a half reservation may change one other copy in each
direction. With both changes, the returning label must split. -/
theorem release (plus minus back truth : Nat)
    (gain : plus ≤ 1) (loss : minus ≤ 1) (t : truth ≤ 2)
    (balance : plus + back = minus + 1) :
    plus + minus + (truth - back) + (back - truth) ≤ 3 := by omega

/-- Moving both copies out of the middle costs at most one net
disagreement after dropping the returning error term. -/
theorem hideCopy (plus minus old truth : Nat)
    (gain : plus ≤ 1) (loss : minus ≤ 1) (t : truth = 0 ∨ truth = 2)
    (both : old = 2 → minus = 0) (neither : old = 0 → plus = 0)
    (limit : old ≤ 2) :
    plus + minus ≤ 1 + (truth - old) + (old - truth) := by omega

/-- Exterior disagreements counted with copy multiplicity. -/
theorem budget (bad drop moved extra missed k total : Nat)
    (balance : bad = drop) (cover : bad ≤ 2*k)
    (stability : moved ≤ bad + drop + extra + 3*missed)
    (rounding : total ≤ moved) :
    total ≤ 4*k + extra + 3*missed := by omega

end LinearMatroid.ReservationPaths
