import LinearMatroid.Decision

/-! The only input to an internal node is a single Boolean answer.
Natural ranks below are witnesses in the proof, never computed by run. -/
namespace LinearMatroid.Comparison
open Offline Decision

abbrev Oracle := Nat → Nat → Bool

def run (le : Oracle) : Code → Nat × Test
  | .answer a => (0,a)
  | .ask x y l r =>
    let p := if le x y then run le l else run le r
    (p.1+1,p.2)

theorem bound (le : Oracle) (c : Code) : (run le c).1 ≤ depth c := by
  induction c with
  | answer => exact Nat.le_refl _
  | ask x y l r il ir =>
    simp only [run,depth]
    split <;> omega

def Represents (xs : IDs) (le : Oracle) (w : Weight) :=
  ∀ x ∈ xs, ∀ y ∈ xs, le x y = true ↔ w x ≤ w y

theorem simulate {xs : IDs} {le : Oracle} {w : Weight} {c : Code}
    (loc : localTo xs c) (h : Represents xs le w) :
    (run le c).2 = execute w c := by
  induction c with
  | answer => rfl
  | ask x y l r il ir =>
    obtain ⟨hx,hy,ml,mr⟩ := loc
    simp only [run,execute,h x hx y hy]
    split
    · exact il ml
    · exact ir mr

structure WeakOrder (xs : IDs) (le : Oracle) : Prop where
  total : ∀ x ∈ xs, ∀ y ∈ xs, le x y = true ∨ le y x = true
  trans : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs,
    le x y = true → le y z = true → le x z = true

def Upper (xs : IDs) (le : Oracle) (u : Test) :=
  ∀ x ∈ xs, ∀ y ∈ xs, u x = true → le x y = true → u y = true

def Dominates (xs : IDs) (le : Oracle) (a b : IDs) :=
  ∀ u, Upper xs le u → b.countP u ≤ a.countP u

private theorem counts {p q : Test} {xs : IDs}
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    xs.countP p ≤ xs.countP q ∧
      ∀ x ∈ xs, p x = false → q x = true → xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨a,b⟩ := ih (fun x hx => h x (by simp [hx]))
    have hy := h y (by simp)
    simp only [List.countP_cons,List.forall_mem_cons]
    cases ep : p y <;> cases eq : q y <;> simp [ep,eq] at hy ⊢ <;> grind

def ranks (xs : IDs) (le : Oracle) : Weight := fun y => xs.countP (fun x => le x y)

variable {xs : IDs} {le : Oracle}

theorem represents (ord : WeakOrder xs le) : Represents xs le (ranks xs le) := by
  intro x hx y hy
  have mono (a b : Nat) (ha : a ∈ xs) (hb : b ∈ xs) (ab : le a b = true) :=
    counts (p:=fun z => le z a) (q:=fun z => le z b) (xs:=xs)
      (fun z hz za => ord.trans z hz a ha b hb za ab)
  refine ⟨fun h => (mono x y hx hy h).1,fun h => ?_⟩
  rcases ord.total x hx y hy with xy|yx
  · exact xy
  cases e : le x y with
  | true => rfl
  | false =>
    have xx := or_self_iff.mp (ord.total x hx x hx)
    exact (Nat.not_lt_of_le h ((mono y x hy hx yx).2 x hx e xx)).elim

private theorem cut (ord : WeakOrder xs le) {u : Test} (up : Upper xs le u)
    (x : Nat) (hx : x ∈ xs) :
    u x = true ↔ xs.countP (fun y => !u y) < ranks xs le x := by
  constructor
  · intro hit
    apply (counts (p:=fun y => !u y) (q:=fun y => le y x) (xs:=xs) ?_).2 x hx
    · simp [hit]
    · exact or_self_iff.mp (ord.total x hx x hx)
    · intro y hy no
      rcases ord.total y hy x hx with h|h
      · exact h
      · simp [up x hx y hy hit h] at no
  · intro h
    cases e : u x with
    | true => rfl
    | false =>
      apply False.elim (Nat.not_lt_of_ge _ h)
      apply (counts _).1
      intro y hy yx
      simp
      cases ey : u y with
      | false => rfl
      | true => exact (Bool.false_ne_true (e.symm.trans (up y hy x hx ey yx))).elim

private theorem threshold (ord : WeakOrder xs le) {u : Test} (up : Upper xs le u)
    {ys : IDs} (sub : ys ⊆ xs) :
    Quota.above (xs.countP (fun y => !u y)+1) (ys.map (ranks xs le)) = ys.countP u := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    have e := cut ord up x (sub (by simp))
    rw [List.map_cons,← List.singleton_append,Quota.above_append,ih (fun y hy => sub (by simp [hy])),
      List.countP_cons]
    cases h : u x <;> simp [Quota.above,Sync.low,List.filter_cons,h] at e ⊢ <;> split <;> simp_all <;> omega

theorem dominance (ord : WeakOrder xs le) {a b : IDs} (ha : a ⊆ xs) (hb : b ⊆ xs)
    (dom : ∀ t, Quota.above t (b.map (ranks xs le)) ≤ Quota.above t (a.map (ranks xs le))) :
    Dominates xs le a b := by
  intro u up
  rw [←threshold ord up hb,←threshold ord up ha]
  exact dom _

end LinearMatroid.Comparison
