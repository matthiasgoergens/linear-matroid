import LinearMatroid.ProjectionPorts

/-! Freeze one exposed triple per failing pass. The next reported
witness avoids all previous triples. A linear potential pays for
skipping representative pairs incident with the frozen set. -/
namespace LinearMatroid.FrozenScreens
variable {α : Type}

theorem avoids (F C N : α → Prop) (a b : α)
    (known : ∀ x, F x → C x)
    (key : ∀ x, C x → N x → x = a ∨ x = b)
    (cleanA : ¬ F a) (cleanB : ¬ F b) :
    ∀ x, F x → ¬ N x := by
  intro x hx h
  rcases key x (known x hx) h with eq|eq <;> subst x <;> contradiction

/-- An earlier triple meets the template, and later witnesses in the
same class must miss each of these distinct template coordinates. -/
theorem holes (S : α → Prop) (picked : List α) (N : α → Prop)
    (nd : picked.Nodup) (inside : ∀ x ∈ picked, S x)
    (avoid : ∀ x ∈ picked, ¬ N x)
    (missing : List α) (cover : ∀ x, S x → ¬ N x → x ∈ missing) :
    picked.length ≤ missing.length :=
  nd.length_le_of_subset (fun x hx => cover x (inside x hx) (avoid x hx))

/-- Each full block has twice as many edges as there are ports.
With no lift failure, at least half of that block pays. -/
theorem blocks (v full bad kept paid : Nat)
    (_count : bad ≤ full)
    (enough : (full-bad)*v ≤ paid)
    (tail : kept ≤ full*(2*v) + 2*v) :
    kept ≤ 2*paid + 2*(bad+1)*v := by
  have h := Nat.sub_mul full bad v
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *
  rw [Nat.mul_left_comm full 2] at tail
  omega

theorem bill (g v frozen rest discarded t paid f d : Nat)
    (skip : g ≤ frozen*v + rest)
    (budget : 2*(t*v) ≤ rest)
    (floor : rest < 2*((t+1)*v))
    (cuts : discarded ≤ t*v)
    (blocks : rest ≤ discarded + 2*paid + 2*(f+1)*v)
    (strength : f = 0 ∨ t < d) :
    g ≤ frozen*v + 4*paid + 4*(min f d+1)*v := by
  by_cases h : f ≤ d
  · rw [Nat.min_eq_left h,Nat.mul_assoc 4]
    rw [Nat.mul_assoc 2] at blocks
    omega
  · have small : t+1 ≤ d := by omega
    have := Nat.mul_le_mul_right v small
    rw [Nat.min_eq_right (by omega : d ≤ f),Nat.mul_assoc 2] at *
    rw [Nat.mul_assoc 4,Nat.add_mul,Nat.one_mul]
    omega

/-- Pay (frozen+1)*v even if every frozen port sees every other port. -/
theorem reserve (m next frozen afterCount v : Nat)
    (half : 2*next ≤ m) (ports : v ≤ 2*m) (step : afterCount ≤ frozen+3) :
    (frozen+1)*v + 4*(afterCount+4)*next ≤ 4*(frozen+4)*m := by
  have a := Nat.mul_le_mul_left (frozen+1) ports
  have b := Nat.mul_le_mul_left (afterCount+4) half
  have c := Nat.mul_le_mul_right m step
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm frozen 2] at a
  rw [Nat.mul_left_comm afterCount 2] at b
  omega
end LinearMatroid.FrozenScreens
