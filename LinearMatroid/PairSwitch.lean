import LinearMatroid.PacketEnergy

namespace LinearMatroid.PairSwitch

variable {I : Type}

/-- Coefficient vectors on the two sides of each pair. -/
abbrev Vec (I : Type) := (I → Bool) × (I → Bool)

def mix (x : Vec I) : Vec I := (fun i => x.1 i ^^ x.2 i, x.2)

/-- Switching to pair coordinates and back leaves all subsequent tests intact. -/
theorem cancel (x : Vec I) : mix (mix x) = x := by
  apply Prod.ext
  · funext i
    simp [mix]
  · rfl

/-- A half-rank scan sees exactly the pair sums. -/
theorem parallel (x : Vec I) :
    (∀ i, (mix x).1 i = false) ↔ x.1 = x.2 := by
  constructor
  · intro h
    funext i
    specialize h i
    simp [mix] at h
    exact h
  · intro h
    simp [mix,h]

/-- The exposed comparison answers recover the routing coins and
identify the two next lists with no loss of independence. -/
def split {A : Type} (row : I → A × A) (coin : I → Bool) : I → A × A :=
  fun i => if coin i then (row i).swap else row i

theorem routing {A : Type} (row : I → A × A) (coin : I → Bool) :
    split (split row coin) coin = row ∧
    ∀ i, (row i).1 ≠ (row i).2 →
      ((split row coin i).1 = (row i).2 ↔ coin i = true) := by
  constructor
  · funext i
    cases e : coin i <;> simp [split,e]
  · intro i h
    cases e : coin i <;> simp [split,e,h]

/-- A decoder of a d-bit history, with a public orientation xor mask,
can be used to decode the d routing coins with exactly the same errors. -/
theorem decode (mask guess coin : I → Bool) (i : I) :
    (guess i ^^ mask i) ≠ coin i ↔ guess i ≠ (coin i ^^ mask i) := by
  cases guess i <;> cases mask i <;> cases coin i <;> decide

end LinearMatroid.PairSwitch
