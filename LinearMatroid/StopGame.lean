import LinearMatroid.Posterior

/-! Unnormalised payoffs. Children are added, even at zero-mass states. -/
namespace LinearMatroid.StopGame

variable {S : Type}

/-- Each action is a pair of child states. The stopping reward is
the best partial report, including the empty report. -/
structure Game (S : Type) where
  reward : S → Rat
  toll : S → Rat
  actions : S → List (S × S)

def best (z : Rat) (f : S → Rat) : List S → Rat
  | [] => z
  | x :: xs => max (f x) (best z f xs)

theorem best_le (z b : Rat) (f : S → Rat) (xs : List S) :
    best z f xs ≤ b ↔ z ≤ b ∧ ∀ x ∈ xs, f x ≤ b := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    simp only [best, List.mem_cons]
    grind

variable (g : Game S)

def value : Nat → S → Rat
  | 0, s => g.reward s
  | d+1, s => best (g.reward s)
      (fun p => value d p.1 + value d p.2 - g.toll s) (g.actions s)

theorem hits (z : Rat) (f : S → Rat) (xs : List S) :
    best z f xs = z ∨ ∃ x ∈ xs, best z f xs = f x := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [best, List.mem_cons]
    by_cases h : best z f xs ≤ f x
    · exact Or.inr ⟨x, Or.inl rfl, by grind⟩
    · have e : max (f x) (best z f xs) = best z f xs := by grind
      rw [e]
      rcases ih with h | ⟨y,hy,r⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, Or.inr hy, r⟩

inductive Earns : Nat → S → Rat → Prop
  | stop (d s) : Earns d s (g.reward s)
  | ask {d s p a b} : p ∈ g.actions s →
      Earns d p.1 a → Earns d p.2 b → Earns (d+1) s (a+b-g.toll s)

theorem attained (d : Nat) (s : S) : Earns g d s (value g d s) := by
  induction d generalizing s with
  | zero => exact .stop _ _
  | succ d ih =>
    rw [value]
    rcases hits (g.reward s)
      (fun p : S × S => value g d p.1 + value g d p.2 - g.toll s)
      (g.actions s) with h | ⟨p,hp,h⟩
    · rw [h]
      exact .stop _ _
    · rw [h]
      exact .ask hp (ih _) (ih _)

def Feasible (B : Nat → S → Rat) (D : Nat) : Prop :=
  (∀ d, d ≤ D → ∀ s, g.reward s ≤ B d s) ∧
  ∀ d, d < D → ∀ s, ∀ p ∈ g.actions s,
    B d p.1 + B d p.2 ≤ B (d+1) s + g.toll s

theorem feasibleValue (D : Nat) : Feasible g (value g) D := by
  have step (d : Nat) (s : S) := (best_le (g.reward s) (value g (d+1) s)
    (fun p : S × S => value g d p.1 + value g d p.2 - g.toll s)
    (g.actions s)).mp (by rw [value]; exact Rat.le_refl)
  constructor
  · intro d _ s
    cases d with
    | zero => exact Rat.le_refl
    | succ i => exact (step i s).1
  · intro d _ s p hp
    have := (step d s).2 p hp
    grind

theorem minimal {B : Nat → S → Rat} {D : Nat} (h : Feasible g B D)
    (d : Nat) (hd : d ≤ D) (s : S) : value g d s ≤ B d s := by
  induction d generalizing s with
  | zero => exact h.1 0 hd s
  | succ d ih =>
    rw [value, best_le]
    refine ⟨h.1 _ hd s, ?_⟩
    intro p hp
    have := h.2 d hd s p hp
    have l := ih (by omega) p.1
    have r := ih (by omega) p.2
    grind

theorem sound {B : Nat → S → Rat} {D : Nat} (h : Feasible g B D)
    {d s v} (t : Earns g d s v) (hd : d ≤ D) : v ≤ B d s := by
  induction t with
  | stop d s => exact h.1 d hd s
  | @ask d s p a b hp _ _ il ir =>
    have := h.2 d hd s p hp
    specialize il (by omega)
    specialize ir (by omega)
    grind

theorem certificate (D : Nat) (root : S) :
    value g D root ≤ 0 ↔ ∃ B, Feasible g B D ∧ B D root ≤ 0 := by
  constructor
  · exact fun h => ⟨_, feasibleValue g D, h⟩
  · rintro ⟨B,h,b⟩
    exact Rat.le_trans (minimal g h D (Nat.le_refl _) root) b

theorem test (D : Nat) (root : S) :
    (∀ v, Earns g D root v → v ≤ 0) ↔
      ∃ B, Feasible g B D ∧ B D root ≤ 0 := by
  constructor
  · exact fun h => (certificate g D root).mp (h _ (attained g D root))
  · rintro ⟨B,h,b⟩ v t
    exact Rat.le_trans (sound g h t (Nat.le_refl _)) b

/-- Expected one-step accounting, including the possibility of
abstaining and returning to the very same problem. -/
theorem liftBound (n removed wrong spill cost price child loss : Rat)
    (safe : spill ≤ wrong)
    (step : 12 * wrong + price * cost ≤ removed)
    (rest : 6 * child ≤ n - removed)
    (lift : loss ≤ wrong + spill + child) :
    6 * loss + price * cost ≤ n := by grind

end LinearMatroid.StopGame
