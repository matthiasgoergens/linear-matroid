import LinearMatroid.Family
import LinearMatroid.Comparison

/-! A quota DAG with a shared leaf. Selecting label 0 consumes one
place in each of two groups. Even the entire strict comparison order
cannot identify a maximum-weight pair. -/
namespace LinearMatroid.DagObstruction
open Offline Comparison

def ground : IDs := [0,1,2,3]

def rules : List Family.Rule :=
  [⟨fun x => decide (x = 0 ∨ x = 1),1⟩,
   ⟨fun x => decide (x = 0 ∨ x = 2),1⟩,
   ⟨fun _ => true,2⟩]

def Pair (a : Test) :=
  Family.Allows rules (ground.filter a) ∧ (ground.filter a).length = 2

theorem at_most_two {a : Test} (h : Family.Allows rules (ground.filter a)) :
    (ground.filter a).length ≤ 2 := by
  have cap := h ⟨fun _ => true,2⟩ (by simp [rules])
  simpa using cap

def Best (w : Weight) (a : Test) :=
  Pair a ∧ ∀ b, Pair b → ((ground.filter b).map w).sum ≤ ((ground.filter a).map w).sum

def weights (top : Nat) : Weight
  | 0 => top
  | 1 => 6
  | 2 => 5
  | 3 => 2
  | x+4 => x+15

def cmp (w : Weight) : Oracle := fun x y => decide (w x ≤ w y)

theorem same_order : cmp (weights 10) = cmp (weights 8) := by
  funext x y
  unfold cmp
  unfold weights
  split <;> split <;> simp <;> omega

private theorem strict {t : Nat} (h : 6 < t) (l : t < 15) : injective (weights t) := by
  intro x y
  unfold weights
  split <;> split <;> simp <;> omega

theorem pairs (a : Test) : Pair a ↔
    ground.filter a = [0,3] ∨ ground.filter a = [1,2] ∨
    ground.filter a = [1,3] ∨ ground.filter a = [2,3] := by
  unfold Pair ground
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [List.filter,h0,h1,h2,h3,Family.Allows,rules,List.countP_cons]

theorem top10 (a : Test) : Best (weights 10) a ↔ ground.filter a = [0,3] := by
  constructor
  · rintro ⟨ok,h⟩
    specialize h (fun x => decide (x = 0 ∨ x = 3)) ((pairs _).mpr (.inl rfl))
    rcases (pairs a).mp ok with e|e|e|e <;> rw [e] at h ⊢ <;> simp [ground,weights] at *
  · intro e
    refine ⟨(pairs a).mpr (.inl e),fun b ok => ?_⟩
    rcases (pairs b).mp ok with f|f|f|f <;> rw [f,e] <;> decide

theorem top8 (a : Test) : Best (weights 8) a ↔ ground.filter a = [1,2] := by
  constructor
  · rintro ⟨ok,h⟩
    specialize h (fun x => decide (x = 1 ∨ x = 2)) ((pairs _).mpr (.inr (.inl rfl)))
    rcases (pairs a).mp ok with e|e|e|e <;> rw [e] at h ⊢ <;> simp [ground,weights] at *
  · intro e
    refine ⟨(pairs a).mpr (.inr (.inl e)),fun b ok => ?_⟩
    rcases (pairs b).mp ok with f|f|f|f <;> rw [f,e] <;> decide

theorem no_common (a : Test) : ¬ (Best (weights 10) a ∧ Best (weights 8) a) := by
  rw [top10,top8]
  rintro ⟨h,g⟩
  rw [h] at g
  contradiction

/-- The input instance is fixed, so a solver may precompute anything
about its supports and capacities before seeing the oracle. -/
theorem no_solver :
    ¬ ∃ solve : Oracle → Test, ∀ w, injective w → Best w (solve (cmp w)) := by
  rintro ⟨solve,correct⟩
  have h := correct (weights 10) (strict (by decide) (by decide))
  rw [same_order] at h
  exact no_common _ ⟨h,correct _ (strict (by decide) (by decide))⟩

end LinearMatroid.DagObstruction
