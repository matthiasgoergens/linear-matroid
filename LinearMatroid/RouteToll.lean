import Std

/-! Counting endpoints of walks of bounded toll. -/
namespace LinearMatroid.RouteToll
variable {α : Type}

/-- Include the current vertex and all continuations. Positive tolls
allow the budget to be used directly as recursion fuel. -/
def walk (adj : α → List α) (toll : α → Nat) (v : α) (budget : Nat) :
    Nat → List α
  | 0 => []
  | k+1 => if toll v ≤ budget then
      v :: (adj v).flatMap (fun z => walk adj toll z (budget - toll v) k)
    else []

theorem sizeFlat (xs : List α) (f : α → List α) (n : Nat)
    (bound : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := bound x
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem count (adj : α → List α) (toll : α → Nat)
    (degree : ∀ v, (adj v).length + 1 ≤ 2^(toll v))
    (v : α) (budget k : Nat) :
    (walk adj toll v budget k).length ≤ 2^budget := by
  induction k generalizing v budget with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    split
    next h =>
      rw [List.length_cons]
      have e := sizeFlat (adj v) (fun z => walk adj toll z (budget - toll v) k)
        (2^(budget-toll v)) (fun z => ih z _)
      have u := Nat.mul_le_mul_right (2^(budget-toll v)) (degree v)
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add, Nat.add_sub_of_le h] at u
      have pos : 0 < 2^(budget-toll v) := Nat.pow_pos (by decide)
      omega
    next => simp

theorem bill (d : Nat) : 2^((d+3)^2) = 2^(d^2) * 64^d * (512 : Nat) := by
  have e : (d+3)^2 = d^2 + 6*d + 9 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm 3 d]
    omega
  rw [e, Nat.pow_add, Nat.pow_add, Nat.pow_mul]

end LinearMatroid.RouteToll
