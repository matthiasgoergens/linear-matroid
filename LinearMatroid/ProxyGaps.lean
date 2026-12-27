import LinearMatroid.ThinView

/-! A proxy need only land in an allowed interval of final gaps.
The list is in the proposed substitute order. -/
namespace LinearMatroid.ProxyGaps

structure Demand where
  lo : Nat
  hi : Nat

/-- Choose nondecreasing gaps, starting at or above floor. -/
def Feasible (floor : Nat) : List Demand → Prop
  | [] => True
  | x :: xs => ∃ g, floor ≤ g ∧ x.lo ≤ g ∧ g ≤ x.hi ∧ Feasible g xs

def Valid (floor : Nat) (xs : List Demand) : Prop :=
  (∀ x ∈ xs, floor ≤ x.hi ∧ x.lo ≤ x.hi) ∧
  xs.Pairwise (fun x y => x.lo ≤ y.hi)

theorem feasible_iff (xs : List Demand) (floor : Nat) :
    Feasible floor xs ↔ Valid floor xs := by
  induction xs generalizing floor with
  | nil => simp [Feasible, Valid]
  | cons x xs ih =>
    rw [Feasible]
    constructor
    · rintro ⟨g,hf,hl,hu,h⟩
      obtain ⟨hs,hp⟩ := (ih g).mp h
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_,hp⟩⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hs y hy
          omega
      · intro y hy
        have := hs y hy
        omega
    · rintro ⟨hs,hp⟩
      obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hp
      have := hs x (by simp)
      refine ⟨max floor x.lo, by omega, by omega, by omega,
        (ih _).mpr ⟨?_,ht⟩⟩
      intro y hy
      have := hx y hy
      have := hs y (List.mem_cons_of_mem _ hy)
      omega

/-- Eight proxies, sampled at rate one eighth. A half hit rate
suffices. D denotes expected log inverse extension probability. -/
theorem volume (m V Q L H privateH info D overhead B : Rat)
    (output : m*(V-Q) ≤ H)
    (code : privateH ≤ m*(V-(V-Q-L)/2)+overhead)
    (chain : H = privateH + info) (thin : 8*info ≤ D)
    (budget : D ≤ 2*m*V + B) :
    2*m*V ≤ m*(12*Q+4*L) + 8*overhead + B := by
  grind

end LinearMatroid.ProxyGaps
