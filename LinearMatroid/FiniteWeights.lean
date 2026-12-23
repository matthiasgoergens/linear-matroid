import LinearMatroid.Decision

/-! A finite test domain for comparison trees, including all possible ties.
On distinct labels each weak order occurs once. The dummy value off the
given labels has no significance. -/
namespace LinearMatroid.FiniteWeights
open Offline

/-- Leave room before each old value and after the largest. -/
private def extend (x : Nat) (v : Weight) (k : Nat) : Weight :=
  fun y => if y = x then k else 2 * v y + 2

private def choices (xs : IDs) (v : Weight) : List Nat :=
  0 :: (xs.map v).eraseDups.flatMap (fun k => [2*k+2, 2*k+3])

/-- Insert each label as a new minimum, tied with an existing class,
or immediately above an existing class. -/
def worlds : IDs → List Weight
  | [] => [fun _ => 0]
  | x :: xs => (worlds xs).flatMap fun v => (choices xs v).map (extend x v)

private theorem place (xs : IDs) (w v : Weight) (x : Nat)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, w a ≤ w b ↔ v a ≤ v b) :
    ∃ k ∈ choices xs v, ∀ a ∈ xs,
      (w a ≤ w x ↔ 2*v a+2 ≤ k) ∧ (w x ≤ w a ↔ k ≤ 2*v a+2) := by
  let below := (xs.filter (fun a => decide (w a ≤ w x))).map v
  have mem (a : Nat) (ha : a ∈ xs) (hl : w a ≤ w x) : v a ∈ below :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hl⟩, rfl⟩
  cases e : below.max? with
  | none =>
    refine ⟨0, by simp [choices], ?_⟩
    intro a ha
    have no : ¬ w a ≤ w x := by
      intro le
      have m := mem a ha le
      simp [List.max?_eq_none_iff.mp e] at m
    omega
  | some b =>
    obtain ⟨mb,upper⟩ := List.max?_eq_some_iff.mp e
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mb
    obtain ⟨hy,ley⟩ := List.mem_filter.mp my
    have ly := of_decide_eq_true ley
    let k := if w y = w x then 2*v y+2 else 2*v y+3
    refine ⟨k,List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
      ⟨v y,List.mem_eraseDups.mpr (List.mem_map_of_mem hy),?_⟩)),?_⟩
    · unfold k
      split <;> simp
    intro a ha
    have u : w a ≤ w x → v a ≤ v y := fun le => upper _ (mem a ha le)
    have := h a ha y hy
    have := h y hy a ha
    unfold k
    split <;> omega

theorem covers (xs : IDs) (w : Weight) :
    ∃ v ∈ worlds xs, ∀ x ∈ xs, ∀ y ∈ xs, w x ≤ w y ↔ v x ≤ v y := by
  induction xs with
  | nil => exact ⟨fun _ => 0, by simp [worlds], by simp⟩
  | cons x xs ih =>
    obtain ⟨v,hv,h⟩ := ih
    obtain ⟨k,hk,p⟩ := place xs w v x h
    refine ⟨extend x v k, List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hk⟩,?_⟩
    intro a ha b hb
    by_cases ax : a = x
    · subst a
      by_cases bx : b = x
      · simp [bx]
      simpa [extend,bx] using (p b ((List.mem_cons.mp hb).resolve_left bx)).2
    have ma := (List.mem_cons.mp ha).resolve_left ax
    by_cases bx : b = x
    · subst b
      simpa [extend,ax] using (p a ma).1
    have mb := (List.mem_cons.mp hb).resolve_left bx
    have := h a ma b mb
    simp only [extend,ite_eq_right ax,ite_eq_right bx]
    omega

end LinearMatroid.FiniteWeights
