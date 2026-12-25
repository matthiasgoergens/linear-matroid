import LinearMatroid.PrefixForest

namespace LinearMatroid.EdgeTimes

/-- Last shared depth, capped at the height of the search. -/
private def common (a b : List Bool) : Nat → Nat
  | 0 => 0
  | h+1 => if a.take (h+1) = b.take (h+1) then h+1 else common a b h

private theorem spec (a b : List Bool) (H : Nat) :
    common a b H ≤ H ∧ ∀ d, d ≤ H → (a.take d = b.take d ↔ d ≤ common a b H) := by
  induction H with
  | zero => simp [common]
  | succ h ih =>
    rw [common]
    split
    · rename_i eq
      refine ⟨Nat.le_refl _, fun d hd => iff_of_true ?_ hd⟩
      simpa only [List.take_take, Nat.min_eq_left hd] using congrArg (List.take d) eq
    · rename_i ne
      refine ⟨Nat.le.step ih.1, fun d hd => ?_⟩
      by_cases le : d ≤ h
      · exact ih.2 d le
      have eq : d = h+1 := by omega
      subst d
      exact iff_of_false ne (Nat.not_le.mpr (Nat.lt_succ_of_le ih.1))

/-- The time of a surviving edge indicates whether the next bits agree.
There is no next bit at depth H, even when the endpoints never split. -/
theorem times {n H : Nat} (F : ForestCount.Edges n) (_short : F.length ≤ n)
    (W : Fin n → List Bool) (len : ∀ x, (W x).length = H) :
    ∃ t : Fin n → Nat, (∀ i, t i ≤ H) ∧ ∀ e ∈ F, ∀ i : Fin n, F[i.val]? = some e →
      ∀ d, d ≤ H → (MaskSpan.inside W d e ↔ d ≤ t i) ∧
        (d < H → d ≤ t i → ((W e.1)[d]? = (W e.2)[d]? ↔ d < t i)) := by
  refine ⟨fun i => match F[i.val]? with
    | none => 0
    | some e => common (W e.1) (W e.2) H, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact Nat.zero_le _
    · exact (spec _ _ _).1
  intro e _ i hi d hd
  simp only [hi, MaskSpan.inside]
  have prefixAt := (spec (W e.1) (W e.2) H).2
  refine ⟨prefixAt d hd, fun lt live => ?_⟩
  have h₁ : d < (W e.1).length := by rwa [len]
  have h₂ : d < (W e.2).length := by rwa [len]
  have step := prefixAt (d+1) lt
  rw [List.take_succ_eq_append_getElem h₁, List.take_succ_eq_append_getElem h₂,
      (prefixAt d hd).mpr live] at step
  rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
  simpa only [Option.some.injEq, List.append_cancel_left_eq, List.cons.injEq, and_true, Nat.succ_le_iff] using step

end LinearMatroid.EdgeTimes
