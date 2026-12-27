import Std

namespace LinearMatroid.BucketRetention

/-- Clear the denominator of the density. Each pair is (size, rank). -/
def total (c : Nat × Nat → Nat) (l : List (Nat × Nat)) := (l.map c).sum

theorem addDeficit (r n : Nat) (l : List (Nat × Nat)) :
    (l.map (fun p => (r*p.1 : Int) - (n*p.2 : Int))).sum =
      (r * total Prod.fst l : Int) - (n * total Prod.snd l : Int) := by
  induction l with
  | nil => simp [total]
  | cons p l ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add] at *
    omega

theorem noSlack (r n : Nat) (l : List (Nat × Nat))
    (lower : ∀ p ∈ l, r * p.1 ≤ n * p.2)
    (eq : r * total Prod.fst l = n * total Prod.snd l) :
    ∀ p ∈ l, r * p.1 = n * p.2 := by
  have weak (s : List (Nat × Nat)) (h : ∀ p ∈ s, r * p.1 ≤ n * p.2) :
      r * total Prod.fst s ≤ n * total Prod.snd s := by
    induction s with
    | nil => simp [total]
    | cons a s ih =>
      have := h a (by simp)
      have := ih (fun p m => h p (by simp [m]))
      simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
      omega
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := lower a (by simp)
    have tail := fun p m => lower p (List.mem_cons_of_mem a m)
    have := weak l tail
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    intro p m
    rcases List.mem_cons.mp m with e|t
    · subst p; omega
    exact ih tail (by omega) p t

theorem oneInversion {α : Type} (x y : α → Nat)
    (cross : ∀ i j, i ≠ j → y i < x j)
    {i j : α} (a : x i < y i) (b : x j < y j) : i = j := by
  by_cases e : i = j
  · exact e
  have := cross i j e
  have := cross j i (Ne.symm e)
  omega

end LinearMatroid.BucketRetention
