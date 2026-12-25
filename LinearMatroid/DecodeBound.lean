import LinearMatroid.ForestCount

/-!
The counting skeleton of a decoding lower bound, as used by
CUT_BARRIER.md.

A deterministic comparison algorithm run on input `z` produces a
transcript `tr z` of answers, and its report is a function `g` of the
transcript.  Suppose a decoder recovers every input from its report
and one of `advs.length` pieces of advice.  Then at most
`2 ^ (t + 1) * advs.length` inputs finish within `t` comparisons.

No probability is used.  With `N` equally likely inputs and
`2 ^ (t + 2) * advs.length ≤ N`, at least half of them need more than
`t` comparisons.
-/
namespace LinearMatroid.DecodeBound

open ForestCount

/-- All binary words of length at most `t`. -/
def shortWords : Nat → List (List Bool)
  | 0 => [[]]
  | t + 1 => shortWords t ++ words (t + 1)

theorem shortWords_length (t : Nat) : (shortWords t).length ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => simp [shortWords]
  | succ t ih =>
    simp only [shortWords, List.length_append, size]
    rw [Nat.pow_succ 2 (t + 1)]
    omega

theorem shortWords_mem (t : Nat) (l : List Bool) (h : l.length ≤ t) : l ∈ shortWords t := by
  induction t with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [shortWords]
  | succ t ih =>
    simp only [shortWords, List.mem_append]
    by_cases e : l.length = t + 1
    · exact Or.inr (e ▸ covers l)
    · exact Or.inl (ih (by omega))

theorem flatMap_length {α β : Type} (f : α → List β) (k : Nat) (l : List α)
    (h : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have a1 := h a (by simp)
    have a2 := ih (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, a1, a2, Nat.succ_mul]
    omega

variable {Z T A : Type}

/-- At most `2 ^ (t + 1) * advs.length` inputs finish within `t`
comparisons, if every input can be decoded from its report and advice. -/
theorem few_fast (zs : List Z) (nd : zs.Nodup) (tr : Z → List Bool) (g : List Bool → T)
    (advs : List A) (dec : T → A → Z)
    (h : ∀ z ∈ zs, ∃ a ∈ advs, dec (g (tr z)) a = z) (t : Nat) :
    (zs.filter (fun z => (tr z).length ≤ t)).length ≤ 2 ^ (t + 1) * advs.length := by
  have sub : zs.filter (fun z => (tr z).length ≤ t)
      ⊆ (shortWords t).flatMap (fun w => advs.map (fun a => dec (g w) a)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := List.mem_filter.mp hz
    obtain ⟨a, ha, e⟩ := h z hz1
    refine List.mem_flatMap.mpr ⟨tr z, shortWords_mem t _ (by simpa using hz2), ?_⟩
    exact List.mem_map.mpr ⟨a, ha, e⟩
  have len := (nd.sublist List.filter_sublist).length_le_of_subset sub
  rw [flatMap_length _ advs.length _ (fun w _ => by simp)] at len
  exact Nat.le_trans len (Nat.mul_le_mul_right _ (shortWords_length t))

/-- If the advice is small against the number of inputs, at least half
the inputs need more than `t` comparisons. -/
theorem half_slow (zs : List Z) (nd : zs.Nodup) (tr : Z → List Bool) (g : List Bool → T)
    (advs : List A) (dec : T → A → Z)
    (h : ∀ z ∈ zs, ∃ a ∈ advs, dec (g (tr z)) a = z) (t : Nat)
    (big : 2 ^ (t + 2) * advs.length ≤ zs.length) :
    2 * (zs.filter (fun z => (tr z).length ≤ t)).length ≤ zs.length := by
  have f := few_fast zs nd tr g advs dec h t
  rw [Nat.pow_succ, Nat.mul_right_comm] at big
  omega

end LinearMatroid.DecodeBound
