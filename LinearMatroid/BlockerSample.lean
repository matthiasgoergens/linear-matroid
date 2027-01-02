import LinearMatroid.SparseCover

/-! Sampling requests for distinct extrema with a private exceptional set. -/
namespace LinearMatroid.BlockerSample
variable {α : Type}

def Top (lt : α → α → Prop) (N D : α → Prop) (x : α) :=
  N x ∧ ¬ D x ∧ ∀ y, N y → ¬ D y → ¬ lt x y

/-- The intrusion depends on the subset of *true* blockers left in place.
Deleting nonblockers cannot unmask a nonblocker above the old answer. -/
theorem intrusion (lt : α → α → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (total : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (N D E : α → Prop) (x y z : α)
    (old : Top lt N D x) (new : Top lt N E y)
    (nz : N z) (live : ¬ E z) (above : lt x z) : D y := by
  by_cases h : D y
  · exact h
  rcases total x y with e | e | e
  · exact (old.2.2 y new.1 h e).elim
  · subst y
    exact (new.2.2 z nz live above).elim
  · exact (new.2.2 z nz live (trans _ _ _ e above)).elim

theorem survives (lt : α → α → Prop) (N D E : α → Prop) (x : α)
    (old : Top lt N D x) (keep : ¬ E x)
    (clear : ∀ z, D z → ¬ E z → N z → ¬ lt x z) : Top lt N E x := by
  refine ⟨old.1,keep,?_⟩
  intro z nz ez
  by_cases dz : D z
  · exact clear z dz ez nz
  · exact old.2.2 z nz dz

/-- A private unused destination extends an arbitrary partial assignment. -/
theorem extend {β : Type} [DecidableEq α] (N : α → β → Prop)
    (S : α → Prop) (f : α → β) (x : α) (b : β)
    (edge : ∀ y, S y → N y (f y))
    (inj : ∀ y z, S y → S z → f y = f z → y = z)
    (hit : N x b) (fresh : ∀ y, S y → ¬ N y b) :
    ∃ g : α → β, (∀ y, (y = x ∨ S y) → N y (g y)) ∧
      ∀ y z, (y = x ∨ S y) → (z = x ∨ S z) → g y = g z → y = z := by
  refine ⟨fun y => if y = x then b else f y, ?_, ?_⟩
  · intro y hy
    dsimp only
    split <;> grind
  · intro y z hy hz e
    dsimp only at e
    split at e <;> split at e <;> grind

/-- Deficit on the sample pays for intrusions there and for all
deleted answers. Scale the sample quantities by the population size. -/
theorem transfer {m s h t d gap del score bad localBad slack out : Nat}
    (size : s ≤ m)
    (pilot : s + del ≤ score + t + 2*d + gap)
    (obstruct : score + localBad ≤ s + d)
    (sample : s*bad ≤ m*(2*localBad + slack))
    (restore : h ≤ out + bad + 2*del) :
    s*h ≤ s*out + m*(2*t + 6*d + 2*gap + slack) := by
  have a := Nat.mul_le_mul_left s restore
  have b := Nat.mul_le_mul_right (2*del) size
  have c := Nat.mul_le_mul_left m
    (show 2*localBad + slack + 2*del ≤ 2*t + 6*d + 2*gap + slack by omega)
  rw [Nat.mul_add, Nat.mul_add] at a
  rw [Nat.mul_add m (2*localBad + slack)] at c
  omega

end LinearMatroid.BlockerSample
