import LinearMatroid.ComponentFold

/-!
The reporting task of CUT_BARRIER.md.

A report is a pair `(early, late)` of label lists.  A list of reports
is valid for a rank function `r`, weights `w` and a threshold `thr`
when every component of the current minor is either small or has a
reported nontrivial cut of its actual weight order, and the same holds
recursively for the restriction to the early side and for the late
side after contracting the early side.

Components are `Runnable.components`: those of `(M / C) | live`.
-/
namespace LinearMatroid.CutTask

open Runnable

/-- The component `comp` of the minor with contracted set `C` is
finished by the reports. -/
inductive Done (r : List Nat → Nat) (w : Nat → Nat) (thr : Nat)
    (reps : List (List Nat × List Nat)) : List Nat → List Nat → Prop
  | small {C comp : List Nat} : comp.length ≤ thr → Done r w thr reps C comp
  | cut {C comp : List Nat} (early late : List Nat) :
      (early, late) ∈ reps → early ≠ [] → late ≠ [] →
      (early ++ late).Perm comp →
      (∀ a ∈ early, ∀ b ∈ late, w a < w b) →
      (∀ c ∈ components r C early, Done r w thr reps C c) →
      (∀ c ∈ components r (early ++ C) late, Done r w thr reps (early ++ C) c) →
      Done r w thr reps C comp

/-- The reports solve the task on the ground set `E`. -/
def Valid (r : List Nat → Nat) (w : Nat → Nat) (thr : Nat)
    (reps : List (List Nat × List Nat)) (E : List Nat) : Prop :=
  ∀ c ∈ components r [] E, Done r w thr reps [] c

variable {r : List Nat → Nat} {w : Nat → Nat} {thr : Nat}

/-- More reports do no harm. -/
theorem Done.mono {reps reps' : List (List Nat × List Nat)} (sub : reps ⊆ reps')
    {C comp : List Nat} (h : Done r w thr reps C comp) : Done r w thr reps' C comp := by
  induction h with
  | small s => exact .small s
  | cut early late mem ne nl perm ord _ _ ih1 ih2 =>
    exact .cut early late (sub mem) ne nl perm ord ih1 ih2

theorem Valid.mono {reps reps' : List (List Nat × List Nat)} (sub : reps ⊆ reps')
    {E : List Nat} (h : Valid r w thr reps E) : Valid r w thr reps' E :=
  fun c hc => (h c hc).mono sub

theorem length_le_flatten {α : Type} (L : List (List α)) (c : List α) (h : c ∈ L) :
    c.length ≤ L.flatten.length := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with e | e
    · subst e
      omega
    · have := ih e
      omega

/-- A component is no larger than the live set. -/
theorem component_length (C live c : List Nat) (h : c ∈ components r C live) :
    c.length ≤ live.length := by
  have a := length_le_flatten _ c h
  have b := (ComponentFold.components_perm r C live).length_eq
  omega

/-- Below the threshold nothing has to be reported. -/
theorem valid_small (E : List Nat) (h : E.length ≤ thr) : Valid r w thr [] E :=
  fun c hc => .small (Nat.le_trans (component_length [] E c hc) h)

/-- A reported cut respects the order: its early side is cheaper. -/
theorem Done.cut_order {reps : List (List Nat × List Nat)} {C comp : List Nat}
    (h : Done r w thr reps C comp) (big : thr < comp.length) :
    ∃ early late, (early, late) ∈ reps ∧ early ≠ [] ∧ late ≠ [] ∧
      (early ++ late).Perm comp ∧ ∀ a ∈ early, ∀ b ∈ late, w a < w b := by
  cases h with
  | small s => omega
  | cut early late mem ne nl perm ord _ _ => exact ⟨early, late, mem, ne, nl, perm, ord⟩

end LinearMatroid.CutTask
