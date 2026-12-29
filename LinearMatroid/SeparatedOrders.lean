import LinearMatroid.LocalOrder

/-! What can be certified from one known suborder alone? -/
namespace LinearMatroid.SeparatedOrders
open Classical LocalOrder
noncomputable section
variable {α : Type}

def outside (C : Mask α) : Mask α := fun x => ¬ C x
def outBit (M : Rank α) (C : Mask α) (x : α) (t : List α) :=
  C x ∧ ¬ takeItem M C x t
def inBit (M : Rank α) (C : Mask α) := pick M (outside C) C

theorem sound (M : Rank α) (C : Mask α) (x : α) (t : List α) :
    (outBit M C x t → ¬ takeItem M allItems x t) ∧
    (inBit M C x t → takeItem M allItems x t) := by
  constructor
  · exact fun h g => h.2 (restrict_take (fun _ _ => trivial) h.1 g)
  · intro h
    refine ⟨trivial, Rank.smaller ?_ h.2⟩
    intro y hy
    by_cases q : C y
    · exact Or.inr ⟨hy.1,q⟩
    · exact Or.inl q

theorem count (M : Rank α) (C : Mask α) (xs : List α) (full : ∀ x, x ∈ xs) :
    tally (outBit M C) xs + M.r C = sizeOfMask C xs ∧
    M.r (outside C) + tally (inBit M C) xs = M.r allItems := by
  have a := greedy_rank M C xs
  rw [show seen C xs = C by funext x; simp [seen,full]] at a
  have b := total M (outside C) C xs
  rw [show pool (outside C) C xs = allItems by
    funext x; simp [pool,outside,seen,full,allItems]; grind] at b
  refine ⟨?_,b⟩
  rw [← a]
  clear full a b
  induction xs with
  | nil => rfl
  | cons x t ih =>
    have : takeItem M C x t → C x := fun h => h.1
    simp only [tally,sizeOfMask,outBit] at ih ⊢
    grind

/-- A common subsequence with few certificates must be short. -/
theorem length_bound (c r rc ro n cert loss : Nat)
    (eq : cert + rc + ro = c + r) (mono : rc ≤ r)
    (cap : ro + c ≤ n) (few : cert ≤ loss) :
    2*c ≤ n + loss := by omega

end
end LinearMatroid.SeparatedOrders
