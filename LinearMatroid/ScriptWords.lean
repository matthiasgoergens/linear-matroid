import LinearMatroid.ScriptCount

namespace LinearMatroid.Runnable.ClientIndex
open PrefixClasses ForestCount

/-- Complete unasked suffixes with zeroes. Forced words use the same
default as treeAsk even if supplied at a different length. -/
def completeWords (f : Forced) (H : Nat) (s : Script) (x : Nat) :=
  List.ofFn (fun i : Fin H => ((f x).getD (s.bits x)).getD i.val false)

def Compatible (f : Forced) (H : Nat) (W : Nat → List Bool) :=
  (∀ x, (W x).length = H) ∧
  ∀ x v, f x = some v → ∀ d, d < H → (W x).getD d false = v.getD d false

theorem compatible (f : Forced) (H : Nat) (s : Script) :
    Compatible f H (completeWords f H s) := by
  refine ⟨fun x => by simp [completeWords], ?_⟩
  intro x v h d lt
  simp [completeWords, h, List.getD_eq_getElem?_getD, lt]

variable (r : List Nat → Nat) (E : List Nat) (f : Forced) (H : Nat)

/-- Every enumerated path is actually taken by a compatible word assignment. -/
theorem complete_path (nd : E.Nodup) {s : Script} (hs : s ∈ scripts (tree r E f H)) :
    actual (completeWords f H s) (tree r E f H) = s := by
  suffices aux : ∀ (u : Prog Endpoints) (p q : Script),
      AtNode (tree r E f H) p u → q ∈ scripts u →
      actual (completeWords f H (p ++ q)) u = q by
    simpa using aux _ [] s (.here _) hs
  intro u
  induction u with
  | ret a =>
    intro p q _ h
    simp [scripts] at h
    simp [actual, h]
  | ask x d k ih =>
    intro p q node h
    obtain ⟨b, tail, ht, rfl⟩ := (mem_ask _ _ _ _).mp h
    have safe := follow node (root r E f H nd x)
    rw [Safe] at safe
    obtain ⟨⟨_, free⟩, lt, eq⟩ := safe.1 rfl
    have len : (p.bits x).length = d := by simpa using eq
    have bit : (completeWords f H (p ++ ((x,d),b) :: tail) x).getD d false = b := by
      have head : (Script.bits (((x,d),b) :: tail) x) = b :: tail.bits x := by
        simp [Script.bits]
      simp only [completeWords, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left lt,
        free, Option.getD_some, Option.getD_none, Script.append, head]
      rw [List.getElem?_append_right (Nat.le_of_eq len), len, Nat.sub_self]
      rfl
    simp only [actual, bit, List.cons.injEq, true_and]
    simpa using ih b (p ++ [((x,d),b)]) tail (node.extend b) ht

theorem word_model {n : Nat} {graph : (Fin n → Bool) → Edges n}
    (nd : E.Nodup) (index : Nat → Option (Fin n))
    (geometry : ∀ W, Compatible f H W → ∃ a : Input graph H,
      Realizes index a (actual W (tree r E f H))) :
    ∀ s ∈ scripts (tree r E f H), ∃ a : Input graph H, Realizes index a s := by
  intro s hs
  have h := geometry _ (compatible f H s)
  rwa [complete_path r E f H nd hs] at h

end LinearMatroid.Runnable.ClientIndex
