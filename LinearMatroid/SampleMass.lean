import Std

namespace LinearMatroid.SampleMass

/-- Sum over independent sampling outcomes with q ways to skip
each label and one way to keep it. -/
def mass (q : Nat) (f : List Nat → Nat) : List Nat → Nat
  | [] => f []
  | x :: xs => q * mass q f xs + mass q (fun s => f (x :: s)) xs

theorem perm (q : Nat) (f : List Nat → Nat)
    (symm : ∀ a b, List.Perm a b → f a = f b) {E L : List Nat} (p : E.Perm L) :
    mass q f E = mass q f L := by
  induction p generalizing f with
  | nil => rfl
  | cons x _ ih =>
    rw [mass, mass, ih f symm, ih (fun s => f (x :: s))
      (fun _ _ h => symm _ _ (.cons x h))]
  | swap x y xs =>
    have eq : (fun s => f (y :: x :: s)) = (fun s => f (x :: y :: s)) :=
      funext fun s => symm _ _ (.swap x y s)
    simp only [mass, Nat.mul_add, eq]
    omega
  | trans _ _ ih jh => exact (ih f symm).trans (jh f symm)

theorem const (q c : Nat) (E : List Nat) :
    mass q (fun _ => c) E = (q+1)^E.length*c := by
  induction E with
  | nil => simp [mass]
  | cons x xs ih =>
    rw [mass, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm _ (q+1),
      Nat.mul_assoc, Nat.add_mul, Nat.one_mul]

theorem add (q : Nat) (f g : List Nat → Nat) (E : List Nat) :
    mass q (fun s => f s + g s) E = mass q f E + mass q g E := by
  induction E generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass, ih, Nat.mul_add]
    omega

theorem scale (q c : Nat) (f : List Nat → Nat) (E : List Nat) :
    mass q (fun s => c*f s) E = c * mass q f E := by
  induction E generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [mass, mass, ih f, ih (fun s => f (x::s)),
      Nat.mul_add, Nat.mul_left_comm q c]

theorem mono (q : Nat) (f g : List Nat → Nat) (E : List Nat)
    (h : ∀ s, List.Sublist s E → f s ≤ g s) : mass q f E ≤ mass q g E := by
  induction E generalizing f g with
  | nil => exact h [] .slnil
  | cons x xs ih =>
    rw [mass, mass]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih f g (fun s hs => h _ (.cons x hs))))
      (ih (fun s => f (x::s)) (fun s => g (x::s)) (fun s hs => h _ (.cons_cons x hs)))

theorem length (q : Nat) (E : List Nat) :
    (q+1) * mass q List.length E = (q+1)^E.length * E.length := by
  induction E with
  | nil => simp [mass]
  | cons x xs ih =>
    have keep : mass q (fun s => (x :: s).length) xs =
        mass q List.length xs + (q+1)^xs.length := by
      exact (add q List.length (fun _ => 1) xs).trans (by rw [const, Nat.mul_one])
    rw [mass, keep, List.length_cons, Nat.pow_succ, Nat.mul_succ, Nat.mul_add,
      Nat.mul_add, Nat.mul_left_comm (q+1) q, ih]
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
      Nat.add_assoc, Nat.add_comm]

end LinearMatroid.SampleMass
