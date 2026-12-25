import LinearMatroid.PacketSpan

namespace LinearMatroid.MonotoneSlots

/-- Each hull must exclude the other actual slot. The hulls need
not be disjoint. -/
theorem decode (a x b c y d : Nat)
    (xl : a ≤ x) (xu : x ≤ b) (yl : c ≤ y) (yu : y ≤ d)
    (left : ¬ (a ≤ y ∧ y ≤ b)) (right : ¬ (c ≤ x ∧ x ≤ d)) :
    (a < c ↔ x < y) ∧ a ≠ c := by omega

/-- Two disjoint ordered prefix cells of candidate ranks cannot both
have a hull straddling the given slot on a strictly monotone row. -/
theorem unique (slot : Nat → Nat) (ok : Nat → Prop)
    (strict : ∀ i j, ok i → ok j → i < j → slot i < slot j)
    (p q : Nat → Prop) (ordered : ∀ i j, p i → q j → i < j)
    (y : Nat) (high : ∃ i, ok i ∧ p i ∧ y ≤ slot i)
    (low : ∃ j, ok j ∧ q j ∧ slot j ≤ y) : False := by
  obtain ⟨i,oi,pi,h⟩ := high
  obtain ⟨j,oj,qj,l⟩ := low
  have := strict i j oi oj (ordered i j pi qj)
  omega

/-- On an arbitrary row, a failed hull test gives a crossing of a
Boolean threshold or an equality. The ranks are in one prefix cell. -/
theorem crossing (slot : Nat → Nat) (y : Nat) (xs : List Nat)
    (low : ∃ i ∈ xs, slot i < y) (high : ∃ i ∈ xs, y ≤ slot i) :
    ∃ pre i j post, xs = pre ++ i :: j :: post ∧
      ((slot i < y ∧ y ≤ slot j) ∨ (slot j < y ∧ y ≤ slot i)) := by
  induction xs with
  | nil => simp at low
  | cons i xs ih =>
    cases xs with
    | nil => simp at low high; omega
    | cons j xs =>
      by_cases e : (slot i < y ↔ slot j < y)
      · have a : ∃ k ∈ j::xs, slot k < y := by grind
        have b : ∃ k ∈ j::xs, y ≤ slot k := by grind
        obtain ⟨pre,k,l,post,h,t⟩ := ih a b
        exact ⟨i::pre,k,l,post,by simp [h],t⟩
      · exact ⟨[],i,j,xs,rfl,by omega⟩

/-- Each selected prefix saves all but its last bit. Use a degree
budget for naming the witnessing incident edge and a small fraction
of total length for the depth code. -/
theorem compression (work selected count delta overhead : Rat)
    (cut : work ≤ 4*selected)
    (code : selected-count ≤ delta + overhead + work/8) :
    work ≤ 8*(delta + overhead + count) := by grind

end LinearMatroid.MonotoneSlots
