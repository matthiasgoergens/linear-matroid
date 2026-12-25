import LinearMatroid.ClientBudget
import LinearMatroid.SplitInterval
import LinearMatroid.SplitAnchors

/-!
One request of the simulator of `SplitRun.lean`, with real comparisons.

`simAsk_response`: a request for bit `d` of `x` returns the actual bit,
leaves the state that `ClientIndex.Response` prescribes (one
`Discount.step` for the actual words if the cache was too short, then
the public filter), and costs at most three comparisons if the cache
was too short and none otherwise.
-/
namespace LinearMatroid.Runnable

open Discount

/-! ### Lists -/

theorem prefix_getD {p l : List Bool} (h : p <+: l) (d : Nat) (hd : d < p.length) (a : Bool) :
    l.getD d a = p.getD d a := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD, List.getElem?_append_left hd]

theorem prefix_snoc {p l : List Bool} (h : p <+: l) (hl : p.length < l.length) (a : Bool) :
    p ++ [l.getD p.length a] <+: l := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hl
  | cons b t => exact ⟨t, by simp [List.getD]⟩

theorem bits_snoc (v : List Bool) (b : Bool) :
    bitsValue (v ++ [b]) = 2 * bitsValue v + (if b then 1 else 0) := by
  simp [bitsValue, List.foldl_append]

theorem mid_arith (bv P r : Nat) (iv : bv * (P * 2) ≤ r ∧ r < bv * (P * 2) + P * 2) :
    (2 * bv + (if decide (bv * (P * 2) + P ≤ r) = true then 1 else 0)) * P ≤ r ∧
    r < (2 * bv + (if decide (bv * (P * 2) + P ≤ r) = true then 1 else 0)) * P + P := by
  rw [bits_step]
  by_cases m : bv * (P * 2) + P ≤ r
  · simp [m] <;> omega
  · simp [m] <;> omega

/-! ### Comparisons with anchors -/

section
variable (anchors : List Nat) (lt : Nat → Nat → Bool)

theorem atLeast_cost (x j : Nat) : (atLeast anchors x j).cost lt ≤ 1 := by
  unfold atLeast
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · simp [cost_bind, cost_less, cost_pure]

variable (rank : Nat → Nat)
  (hat : ∀ x j, (atLeast anchors x j).val lt = decide (j ≤ rank x))

include hat in
theorem hitTest_val (x low hi : Nat) :
    (hitTest anchors x low hi).val lt = decide (low ≤ rank x ∧ rank x < hi) := by
  unfold hitTest
  rw [val_bind, hat]
  by_cases a : low ≤ rank x
  · by_cases b : hi ≤ rank x
    · have nb : ¬ rank x < hi := by omega
      simp [a, b, nb, val_bind, hat, val_pure]
    · have nb : rank x < hi := by omega
      simp [a, b, nb, val_bind, hat, val_pure]
  · simp [a, val_pure]

theorem hitTest_cost (x low hi : Nat) : (hitTest anchors x low hi).cost lt ≤ 2 := by
  unfold hitTest
  rw [cost_bind]
  have a := atLeast_cost anchors lt x low
  split
  · rw [cost_bind, cost_pure]
    have b := atLeast_cost anchors lt x hi
    omega
  · rw [cost_pure]
    omega

/-! ### One uncached request -/

variable (ts : List Cand) (H : Nat) (R : Nat → List Bool)
  (hR : ∀ x, R x = wordBits (rank x) H) (hrank : ∀ x, rank x < 2 ^ H)

include hat hR hrank in
theorem refine_exact (s : Sim) (x d : Nat)
    (short : ∀ c ∈ ts, (c.word x).length ≤ H)
    (hv : s.st.cache x <+: R x) (len : (s.st.cache x).length = d) (hd : d < H)
    (deep : d < (target ts Cand.word H s.st x).length) :
    (refine ts anchors H s x).val lt
      = { s with st := step ts Cand.word R H s.st x ((R x).getD d false) } ∧
    (refine ts anchors H s x).cost lt ≤ 3 ∧
    ((step ts Cand.word R H s.st x ((R x).getD d false)).cache x).getD d false
      = (R x).getD d false := by
  have t3 : (target ts Cand.word H s.st x).length ≤ H :=
    walk_len ts Cand.word s.st.wt x (tot s.st.wt ts) H short H (s.st.cache x) (by omega)
  have iq := interval H (rank x) _ (hrank x) t3
  rw [← hR] at iq
  have costT := hitTest_cost anchors lt x
    (bitsValue (target ts Cand.word H s.st x) * 2 ^ (H - (target ts Cand.word H s.st x).length))
    (bitsValue (target ts Cand.word H s.st x) * 2 ^ (H - (target ts Cand.word H s.st x).length)
      + 2 ^ (H - (target ts Cand.word H s.st x).length))
  by_cases hit : target ts Cand.word H s.st x <+: R x
  · have hv' := iq.mp hit
    have val : (refine ts anchors H s x).val lt
        = { s with st := stepWith ts Cand.word H true s.st x false } := by
      unfold refine
      rw [val_bind, hitTest_val anchors lt rank hat]
      simp [hv', val_pure]
    have cost : (refine ts anchors H s x).cost lt ≤ 3 := by
      unfold refine
      rw [cost_bind, hitTest_val anchors lt rank hat]
      simp only [hv', and_self, decide_true, ↓reduceIte, cost_pure]
      omega
    have e : (step ts Cand.word R H s.st x ((R x).getD d false)).cache x
        = target ts Cand.word H s.st x := by
      rw [step_eq]
      simp [hit, stepWith, setAt]
    refine ⟨?_, cost, ?_⟩
    · rw [val, step_eq]
      simp [hit, stepWith]
    · rw [e]
      exact (prefix_getD hit d deep false).symm
  · have hv' : ¬ (bitsValue (target ts Cand.word H s.st x)
          * 2 ^ (H - (target ts Cand.word H s.st x).length) ≤ rank x ∧
        rank x < bitsValue (target ts Cand.word H s.st x)
          * 2 ^ (H - (target ts Cand.word H s.st x).length)
          + 2 ^ (H - (target ts Cand.word H s.st x).length)) := fun c => hit (iq.mpr c)
    have val : (refine ts anchors H s x).val lt
        = { s with st := (stepWith ts Cand.word H false s.st x
              (decide (bitsValue (s.st.cache x) * 2 ^ (H - (s.st.cache x).length)
                + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x))) } := by
      unfold refine
      rw [val_bind, hitTest_val anchors lt rank hat]
      simp [hv', val_bind, val_pure, hat]
    have cost : (refine ts anchors H s x).cost lt ≤ 3 := by
      unfold refine
      rw [cost_bind, hitTest_val anchors lt rank hat]
      have a := atLeast_cost anchors lt x (bitsValue (s.st.cache x)
        * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1))
      simp only [hv', decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, cost_pure]
      omega
    have hlen : (s.st.cache x).length < H := by omega
    have pre : s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)]
        <+: R x := by
      have iv := (interval H (rank x) (s.st.cache x) (hrank x) (by omega)).mp (by rw [← hR]; exact hv)
      have pe : 2 ^ (H - (s.st.cache x).length) = 2 ^ (H - (s.st.cache x).length - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [pe] at iv
      have goal := (interval H (rank x) (s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)])
        (hrank x) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).mpr
      rw [hR]
      apply goal
      have l : H - (s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)]).length
          = H - (s.st.cache x).length - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [l, bits_snoc, pe]
      exact mid_arith _ _ _ iv
    have eqb : decide (bitsValue (s.st.cache x) * 2 ^ (H - (s.st.cache x).length)
          + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x) = (R x).getD d false := by
      have g := prefix_getD pre d (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) false
      rw [g, ← len]
      simp [List.getD]
    have e : (step ts Cand.word R H s.st x ((R x).getD d false)).cache x
        = s.st.cache x ++ [(R x).getD d false] := by
      rw [step_eq]
      simp [hit, stepWith, setAt]
    refine ⟨?_, cost, ?_⟩
    · rw [val, step_eq, eqb]
      simp [hit]
    · rw [e, ← len]
      simp [List.getD]

/-! ### One request -/

include hat hR hrank in
/-- The comparison implementation of one request meets the interface
of `ClientBudget.lean`, given that an uncached request reaches below
the requested depth. -/
theorem simAsk_response (forced : Nat → Option (List Bool)) (s : St Cand) (i x d : Nat)
    (hf : forced x = none) (hd : d < H)
    (hv : s.cache x <+: R x) (hle : d ≤ (s.cache x).length)
    (short : ∀ c ∈ ts, (c.word x).length ≤ H)
    (deep : (s.cache x).length ≤ d → d < (target ts Cand.word H s x).length) :
    ClientIndex.Response lt ts R H (simAsk ts anchors H forced) s i x d := by
  simp only [ClientIndex.Response, simAsk, StateT.run]
  by_cases miss : (s.cache x).length ≤ d
  · have len : (s.cache x).length = d := by omega
    obtain ⟨v1, c1, g1⟩ := refine_exact anchors lt rank hat ts H R hR hrank
      ⟨s, i⟩ x d short hv len hd (deep miss)
    have e : stage ts anchors H ⟨s, i⟩ x d = refine ts anchors H ⟨s, i⟩ x := by
      simp [stage, miss]
    constructor
    · simp only [simAskP, val_bind, val_pure, e, v1]
      simp only [List.getD_eq_getElem?_getD] at g1
      simp [pubSim, hf, ClientIndex.buy, ClientIndex.publish, ClientIndex.bit, miss, g1]
    · simp only [simAskP, cost_bind, cost_pure, e, ClientIndex.charge, miss, ↓reduceIte]
      omega
  · have e : stage ts anchors H ⟨s, i⟩ x d = pure ⟨s, i⟩ := by simp [stage, miss]
    have g : (s.cache x).getD d false = (R x).getD d false :=
      (prefix_getD hv d (by omega) false).symm
    constructor
    · simp only [simAskP, val_bind, val_pure, e]
      simp only [List.getD_eq_getElem?_getD] at g
      simp [pubSim, hf, ClientIndex.buy, ClientIndex.publish, ClientIndex.bit, miss, g]
    · simp [simAskP, cost_bind, cost_pure, e, ClientIndex.charge, miss]

/-! ### The whole play -/

open ClientIndex in
include hat hR hrank in
/-- The simulator meets the interface of `ClientBudget.lean`. -/
theorem split_answers (r : List Nat → Nat) (E : List Nat) (f : Forced) (nd : E.Nodup) :
    Answers r E f H R lt (simAsk (candidates r E f H) anchors H f) :=
  fun s i x d _ free small hv hle deep =>
    simAsk_response anchors lt rank hat (candidates r E f H) H R hR hrank f s i x d free small
      hv hle (fun c hc => candidate_short r E f H nd c hc x) deep

open ClientIndex in
include hat hR hrank in
/-- Playing the client tree with the comparison simulator costs at most
`(15 (B + n) + 24) / 2` comparisons, when the tree has at most `2 ^ B`
scripts. -/
theorem split_play_budget (r : List Nat → Nat) (E : List Nat) (f : Forced) (nd : E.Nodup)
    (size : ∀ y ∈ E, (R y).length = H) (B : Nat)
    (count : (scripts (tree r E f H)).length ≤ 2 ^ B) :
    2 * (((play (simAsk (candidates r E f H) anchors H f) (tree r E f H)).run
        ⟨initial E f, 0⟩).cost lt) ≤ 15 * (B + E.length) + 24 :=
  play_budget nd size B count (split_answers anchors lt rank hat H R hR hrank r E f nd)

end

open ClientIndex in
/-- The same with nothing assumed about the anchors except that they
are sorted: the words are the anchor ranks, the height is `heightOf`. -/
theorem split_play_sorted (w : Nat → Nat) (lt : Nat → Nat → Bool)
    (ord : ∀ x y, lt x y = decide (w x < w y)) (anchors : List Nat)
    (sorted : anchors.Pairwise (fun a b => w a ≤ w b))
    (r : List Nat → Nat) (E : List Nat) (f : Forced) (nd : E.Nodup) (B : Nat)
    (count : (scripts (tree r E f (heightOf anchors.length))).length ≤ 2 ^ B) :
    2 * (((play (simAsk (candidates r E f (heightOf anchors.length)) anchors
              (heightOf anchors.length) f)
            (tree r E f (heightOf anchors.length))).run ⟨initial E f, 0⟩).cost lt)
      ≤ 15 * (B + E.length) + 24 :=
  split_play_budget anchors lt (anchorRank w anchors)
    (atLeast_val w lt ord anchors sorted) (heightOf anchors.length)
    (fun x => wordBits (anchorRank w anchors x) (heightOf anchors.length))
    (fun _ => rfl) (anchorRank_lt w anchors) r E f nd
    (fun _ _ => wordBits_length _ _) B count

end LinearMatroid.Runnable
