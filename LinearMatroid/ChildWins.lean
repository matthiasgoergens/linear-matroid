import LinearMatroid.TerminalPartition

namespace LinearMatroid.Runnable.TerminalPartition

private theorem anchor_le {w : Nat → Nat} {x y : Nat} (le : w x ≤ w y)
    (anchors : List Nat) : anchorRank w anchors x ≤ anchorRank w anchors y := by
  unfold anchorRank
  induction anchors with
  | nil => simp
  | cons a anchors ih =>
    by_cases h : w a ≤ w x
    · simp [h, Nat.le_trans h le, ih]
    by_cases k : w a ≤ w y
    · simp [h,k]; omega
    simp [h,k,ih]

private theorem bit_lt {a b H d : Nat} (lt : d < H)
    (pref : (wordBits a H).take d = (wordBits b H).take d)
    (zero : (wordBits a H).getD d false = false)
    (one : (wordBits b H).getD d false = true) : a < b := by
  induction H generalizing d a b with
  | zero => omega
  | succ H ih =>
    simp only [wordBits] at pref zero one
    cases d with
    | zero =>
      split at zero <;> split at one <;> simp at zero one <;> omega
    | succ d =>
      split at pref <;> split at pref <;>
        simp only [List.take_succ_cons,List.cons.injEq] at pref
      · rename_i ha hb
        rw [ite_eq_left ha,List.getD_cons_succ] at zero
        rw [ite_eq_left hb,List.getD_cons_succ] at one
        have := ih (by omega : d < H) pref.2 zero one
        omega
      · cases pref.1
      · cases pref.1
      · rename_i ha hb
        rw [ite_eq_right ha,List.getD_cons_succ] at zero
        rw [ite_eq_right hb,List.getD_cons_succ] at one
        exact ih (by omega) pref.2 zero one

/-- Within a common prefix every member of the zero side is
cheaper than every member of the one side. Thus restriction
on the left and contraction on the right preserve winners. -/
theorem child_wins {r : List Nat → Nat} (law : Lawful r) (w : Nat → Nat)
    (anchors : List Nat) {C g : List Nat} {d : Nat} (lt : d < heightOf anchors.length)
    (same : Same (ClientIndex.rankWords w anchors (heightOf anchors.length)) d g) :
    let z := ClientGeometry.sides (ClientIndex.rankWords w anchors (heightOf anchors.length)) d g
    (∀ x ∈ z.1, Wins r w C z.1 x ↔ Wins r w C g x) ∧
    (∀ x ∈ z.2, Wins r w (z.1 ++ C) z.2 x ↔ Wins r w C g x) := by
  let p := fun x => (ClientIndex.rankWords w anchors (heightOf anchors.length) x).getD d false
  have sep (x y : Nat) (hx : x ∈ g) (hy : y ∈ g) (a : p x = false) (b : p y = true) :
      w x < w y := by
    have key := bit_lt (a := anchorRank w anchors x) (b := anchorRank w anchors y)
      lt (same x hx y hy) a b
    exact Nat.lt_of_not_ge fun h => Nat.not_le_of_lt key (anchor_le h anchors)
  change (∀ x ∈ g.filter (fun y => !p y), Wins r w C (g.filter (fun y => !p y)) x ↔ _) ∧
    (∀ x ∈ g.filter p, Wins r w (g.filter (fun y => !p y) ++ C) (g.filter p) x ↔ _)
  constructor
  · intro x hx
    obtain ⟨mx, px⟩ := List.mem_filter.mp hx
    have lo : p x = false := by simpa using px
    unfold Wins
    apply iff_of_eq
    apply congrArg (· = true)
    apply gain_congr law
    intro y
    simp only [below,List.mem_append,List.mem_filter,decide_eq_true_eq,Bool.not_eq_true']
    have h : y ∈ g → w y < w x → p y = false := by
      intro my less
      cases py : p y with
      | false => rfl
      | true => have := sep x y mx my lo py; omega
    grind
  · intro x hx
    obtain ⟨mx, px⟩ := List.mem_filter.mp hx
    unfold Wins
    apply iff_of_eq
    apply congrArg (· = true)
    apply gain_congr law
    intro y
    simp only [below,List.mem_append,List.mem_filter,decide_eq_true_eq,Bool.not_eq_true']
    have h : y ∈ g → p y = false → w y < w x := fun my py => sep y x my mx py px
    grind

end LinearMatroid.Runnable.TerminalPartition
