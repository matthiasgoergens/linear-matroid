import LinearMatroid.SplitSort
import LinearMatroid.SplitInterval
import LinearMatroid.SplitTree

/-!
The simulator of `SplitRun.lean` follows the machine of `Discount.lean`.

`refine_spec`: an uncached request, run with real comparisons, is one
`Discount.step` for the actual words, costs at most three comparisons,
and leaves a longer cache that is still a prefix of the actual word.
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
theorem refine_spec (s : Sim) (x : Nat)
    (short : ∀ c ∈ ts, (c.word x).length ≤ H)
    (cont : ∀ c ∈ ts, 0 < s.st.wt c → Strict (s.st.cache x) (c.word x))
    (pos : 0 < tot s.st.wt ts)
    (hv : s.st.cache x <+: R x) (hlen : (s.st.cache x).length < H) :
    (∃ b, ((refine ts anchors H s x).val lt).st = step ts Cand.word R H s.st x b) ∧
    ((refine ts anchors H s x).val lt).answered = s.answered ∧
    ((refine ts anchors H s x).val lt).st.cache x <+: R x ∧
    (s.st.cache x).length < (((refine ts anchors H s x).val lt).st.cache x).length ∧
    (∀ y, y ≠ x → ((refine ts anchors H s x).val lt).st.cache y = s.st.cache y) ∧
    (refine ts anchors H s x).cost lt ≤ 3 := by
  obtain ⟨t1, t2, t3⟩ := target_spec ts Cand.word H s.st x short cont pos (by omega)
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
    rw [val]
    refine ⟨⟨false, ?_⟩, rfl, ?_, ?_, ?_, cost⟩
    · rw [step_eq]
      simp [hit]
    · simp [stepWith, setAt, hit]
    · simp only [stepWith, setAt, ↓reduceIte]
      exact t2
    · intro y hy
      simp [stepWith, setAt, hy]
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
    rw [val]
    refine ⟨⟨decide (bitsValue (s.st.cache x) * 2 ^ (H - (s.st.cache x).length)
                + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x), ?_⟩, rfl, ?_, ?_, ?_, cost⟩
    · rw [step_eq]
      simp [hit]
    · -- the bought bit is the next bit of the actual word
      have iv := (interval H (rank x) (s.st.cache x) (hrank x) (by omega)).mp (by rw [← hR]; exact hv)
      have pe : 2 ^ (H - (s.st.cache x).length) = 2 ^ (H - (s.st.cache x).length - 1) * 2 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [pe] at iv
      have goal := (interval H (rank x) (s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)])
        (hrank x) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).mpr
      simp only [stepWith, setAt, ↓reduceIte, Bool.false_eq_true]
      rw [hR]
      apply goal
      have l : H - (s.st.cache x ++ [decide (bitsValue (s.st.cache x)
          * 2 ^ (H - (s.st.cache x).length) + 2 ^ (H - (s.st.cache x).length - 1) ≤ rank x)]).length
          = H - (s.st.cache x).length - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [l, bits_snoc, pe]
      exact mid_arith _ _ _ iv
    · simp [stepWith, setAt]
    · intro y hy
      simp [stepWith, setAt, hy]

end

/-! ### The whole walk -/

/-- The answers recorded for label `x`. -/
def bitsAt (l : List (Nat × Bool)) (x : Nat) : List Bool :=
  (l.filter (fun p => p.1 == x)).map (fun p => p.2)

theorem bitsAt_append (a b : List (Nat × Bool)) (x : Nat) :
    bitsAt (a ++ b) x = bitsAt a x ++ bitsAt b x := by
  simp [bitsAt]

theorem bitsAt_cons_self (x : Nat) (b : Bool) (l : List (Nat × Bool)) :
    bitsAt ((x, b) :: l) x = b :: bitsAt l x := by
  simp [bitsAt]

theorem bitsAt_single_ne (x y : Nat) (b : Bool) (h : y ≠ x) : bitsAt [(x, b)] y = [] := by
  have : x ≠ y := fun e => h e.symm
  simp [bitsAt, this]

theorem ans_getD (pre suf : List (Nat × Bool)) (x : Nat) (b a : Bool) :
    ((pre ++ (x, b) :: suf).map (fun p => p.2)).getD pre.length a = b := by
  simp [List.getD]

theorem paths_none {α : Type} (forced : Nat → Option (List Bool)) (x d : Nat)
    (k : Bool → Req α) (hf : forced x = none) (suf : List (Nat × Bool))
    (h : suf ∈ paths forced (.ask x d k)) :
    ∃ b suf', suf = (x, b) :: suf' ∧ suf' ∈ paths forced (k b) := by
  simp only [paths, hf, List.mem_append, List.mem_map] at h
  rcases h with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · exact ⟨false, l, rfl, hl⟩
  · exact ⟨true, l, rfl, hl⟩

/-- Along every path the requests for a label ask for its bits in
order, below the height, and only for labels of `E`. -/
def WF {α : Type} (forced : Nat → Option (List Bool)) (H : Nat) (E : List Nat) :
    List (Nat × Bool) → Req α → Prop
  | _, .ret _ => True
  | pre, .ask x d k =>
    d < H ∧ x ∈ E ∧ (forced x = none → d = (bitsAt pre x).length) ∧
    ∀ b, (forced x = none → WF forced H E (pre ++ [(x, b)]) (k b)) ∧
         (forced x ≠ none → WF forced H E pre (k b))

section
variable (anchors : List Nat) (lt : Nat → Nat → Bool) (rank : Nat → Nat)
  (hat : ∀ x j, (atLeast anchors x j).val lt = decide (j ≤ rank x))
  (ts : List Cand) (H : Nat) (R : Nat → List Bool)
  (hR : ∀ x, R x = wordBits (rank x) H) (hrank : ∀ x, rank x < 2 ^ H)
  (forced : Nat → Option (List Bool)) (E : List Nat) (T : Cand) (s₀ : St Cand)
  (short : ∀ c ∈ ts, ∀ x, (c.word x).length ≤ H)

include hat hR hrank short in
theorem stage_spec {α : Type} (s : Sim) (pre : List (Nat × Bool)) (x d m : Nat)
    (k : Bool → Req α)
    (hd : d < H) (hxE : x ∈ E) (hcnt : forced x = none → d = (bitsAt pre x).length)
    (reach : Reach ts Cand.word R H E T s₀ s.st m)
    (I1 : ∀ c ∈ ts, 0 < s.st.wt c → ∃ suf, c.log = pre ++ suf ∧ suf ∈ paths forced (.ask x d k))
    (I2 : ∀ y, forced y = none → bitsAt pre y <+: s.st.cache y)
    (I3 : ∀ y, s.st.cache y <+: R y)
    (I5 : ∀ y wd, forced y = some wd → s.st.cache y = wd ∧ wd.length = H)
    (pos : 0 < tot s.st.wt ts)
    (s1 : Sim) (hs1 : s1 = (stage ts anchors H s x d).val lt)
    (c1 : Nat) (hc1 : c1 = (stage ts anchors H s x d).cost lt) :
    ∃ j1, Reach ts Cand.word R H E T s₀ s1.st (m + j1) ∧ c1 ≤ 3 * j1 ∧
      s1.answered = s.answered ∧ (∀ y, s1.st.cache y <+: R y) ∧
      d < (s1.st.cache x).length ∧ (∀ y, s.st.cache y <+: s1.st.cache y) ∧
      (∀ y wd, forced y = some wd → s1.st.cache y = wd) ∧
      (∀ c, s1.st.wt c ≤ s.st.wt c) := by
  by_cases hu : (s.st.cache x).length ≤ d
  · have e : stage ts anchors H s x d = refine ts anchors H s x := by simp [stage, hu]
    rw [e] at hs1 hc1
    have hf : forced x = none := by
      cases h : forced x with
      | none => rfl
      | some wd =>
        have := I5 x wd h
        rw [this.1] at hu
        omega
    have len : (s.st.cache x).length = d := by
      have := (I2 x hf).length_le
      have := hcnt hf
      omega
    have eqc : bitsAt pre x = s.st.cache x :=
      (I2 x hf).eq_of_length (by have := hcnt hf; omega)
    have cont : ∀ c ∈ ts, 0 < s.st.wt c → Strict (s.st.cache x) (c.word x) := by
      intro c hc hw
      obtain ⟨suf, hl, hs⟩ := I1 c hc hw
      obtain ⟨b, suf', rfl, _⟩ := paths_none forced x d k hf suf hs
      have w : c.word x = s.st.cache x ++ b :: bitsAt suf' x := by
        show bitsAt c.log x = _
        rw [hl, bitsAt_append, bitsAt_cons_self, eqc]
      rw [w]
      refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [List.length_append, List.length_cons]
      omega
    obtain ⟨⟨b, hb⟩, r2, r3, r4, r5, r6⟩ :=
      refine_spec anchors lt rank hat ts H R hR hrank s x (fun c hc => short c hc x) cont pos
        (I3 x) (by omega)
    rw [← hs1] at hb r2 r3 r4 r5
    rw [← hc1] at r6
    have g := grow ts Cand.word R H s.st x b (fun c hc => short c hc x)
    rw [← hb] at g
    refine ⟨1, ?_, by omega, r2, ?_, by omega, g, ?_, ?_⟩
    · rw [hb]
      exact Reach.ask x b reach hxE cont
    · intro y
      by_cases hy : y = x
      · subst hy
        exact r3
      · rw [r5 y hy]
        exact I3 y
    · intro y wd hy
      have ne : y ≠ x := fun e => by
        subst e
        rw [hf] at hy
        cases hy
      rw [r5 y ne]
      exact (I5 y wd hy).1
    · intro c
      rw [hb]
      exact step_le ts Cand.word R H s.st x b c
  · have e : stage ts anchors H s x d = pure s := by simp [stage, hu]
    rw [e, val_pure] at hs1
    rw [e, cost_pure] at hc1
    subst hs1
    exact ⟨0, reach, by omega, rfl, I3, by omega, fun y => List.prefix_refl _,
      fun y wd hy => (I5 y wd hy).1, fun c => Nat.le_refl _⟩

/-- The state after publishing `bit` as the next recorded answer. -/
def pubState (s1 : Sim) (bit : Bool) : Sim :=
  { st := { wt := fun c => if c.ans.getD s1.answered (!bit) == bit then s1.st.wt c else 0
            cache := s1.st.cache }
    answered := s1.answered + 1 }

theorem run_ask_val {α : Type} (x d : Nat) (k : Bool → Req α) (s : Sim) :
    (runTree (simAsk ts anchors H forced) (.ask x d k) s).val lt
      = (runTree (simAsk ts anchors H forced)
          (k (publish forced ((stage ts anchors H s x d).val lt) x d).1)
          (publish forced ((stage ts anchors H s x d).val lt) x d).2).val lt := by
  simp only [runTree, simAsk, val_bind, val_pure]

theorem run_ask_cost {α : Type} (x d : Nat) (k : Bool → Req α) (s : Sim) :
    (runTree (simAsk ts anchors H forced) (.ask x d k) s).cost lt
      = (stage ts anchors H s x d).cost lt +
        (runTree (simAsk ts anchors H forced)
          (k (publish forced ((stage ts anchors H s x d).val lt) x d).1)
          (publish forced ((stage ts anchors H s x d).val lt) x d).2).cost lt := by
  simp only [runTree, simAsk, val_bind, cost_bind, val_pure, cost_pure]
  omega

include hat hR hrank short in
/-- Walking the request tree with the simulator is a run of the
machine, and costs at most three comparisons per uncached request. -/
theorem run_spec {α : Type} (hT : T ∈ ts) (tr : ∀ x, T.word x <+: R x)
    (w0 : 2 ^ E.length ≤ s₀.wt T) :
    ∀ (t : Req α) (s : Sim) (pre : List (Nat × Bool)) (m : Nat),
      WF forced H E pre t →
      Reach ts Cand.word R H E T s₀ s.st m →
      (∀ c ∈ ts, 0 < s.st.wt c → ∃ suf, c.log = pre ++ suf ∧ suf ∈ paths forced t) →
      (∀ y, forced y = none → bitsAt pre y <+: s.st.cache y) →
      (∀ y, s.st.cache y <+: R y) →
      s.answered = pre.length →
      (∀ y wd, forced y = some wd → s.st.cache y = wd ∧ wd.length = H) →
      T.log = pre ++ truePath forced R t →
      ∃ j, Reach ts Cand.word R H E T s₀
            ((runTree (simAsk ts anchors H forced) t s).val lt).2.st (m + j) ∧
          (runTree (simAsk ts anchors H forced) t s).cost lt ≤ 3 * j := by
  intro t
  induction t with
  | ret a =>
    intro s pre m _ reach _ _ _ _ _ _
    simp only [runTree, val_pure, cost_pure]
    exact ⟨0, reach, Nat.le_refl _⟩
  | ask x d k ih =>
    intro s pre m wf reach I1 I2 I3 I4 I5 I7
    simp only [WF] at wf
    obtain ⟨hd, hxE, hcnt, hk⟩ := wf
    have inv := (invariant ts Cand.word R H E T hT tr short s₀ s.st m reach).2
    have posT : 0 < s.st.wt T := by
      have a : s₀.wt T / 2 ^ E.length ≤ s₀.wt T / 2 ^ cov Cand.word E T s.st.cache :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (cov_le Cand.word E T s.st.cache))
          (Nat.two_pow_pos _)
      have b : 0 < s₀.wt T / 2 ^ E.length := Nat.div_pos w0 (Nat.two_pow_pos _)
      omega
    have pos : 0 < tot s.st.wt ts := Nat.lt_of_lt_of_le posT (mem_le s.st.wt ts T hT)
    obtain ⟨j1, q1, q2, q3, q4, q5, q6, q7, q8⟩ :=
      stage_spec anchors lt rank hat ts H R hR hrank forced E T s₀ short s pre x d m k
        hd hxE hcnt reach I1 I2 I3 I5 pos _ rfl _ rfl
    rw [run_ask_val, run_ask_cost]
    generalize (stage ts anchors H s x d).val lt = s1 at *
    generalize (stage ts anchors H s x d).cost lt = c1 at *
    have bitR : (R x).getD d false = (s1.st.cache x).getD d false :=
      prefix_getD (q4 x) d q5 false
    have ans : s1.answered = pre.length := by rw [q3]; exact I4
    cases hf : forced x with
    | some wd =>
      have pub : publish forced s1 x d = ((s1.st.cache x).getD d false, s1) := by
        simp [publish, hf]
      rw [pub]
      dsimp only
      have cw := q7 x wd hf
      obtain ⟨j2, r1, r2⟩ := ih ((s1.st.cache x).getD d false) s1 pre (m + j1)
        ((hk _).2 (by simp [hf]))
        q1
        (by
          intro c hc hw
          obtain ⟨suf, hl, hs⟩ := I1 c hc (Nat.lt_of_lt_of_le hw (q8 c))
          refine ⟨suf, hl, ?_⟩
          simp only [paths, hf] at hs
          rw [cw]
          exact hs)
        (fun y hy => (I2 y hy).trans (q6 y))
        q4
        ans
        (fun y wd' hy => ⟨q7 y wd' hy, (I5 y wd' hy).2⟩)
        (by
          rw [I7]
          simp only [truePath, hf]
          rw [bitR])
      exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact r1, by omega⟩
    | none =>
      have pub : publish forced s1 x d
          = ((s1.st.cache x).getD d false, pubState s1 ((s1.st.cache x).getD d false)) := by
        simp [publish, hf, pubState]
      rw [pub]
      dsimp only
      generalize hbit : (s1.st.cache x).getD d false = bit at *
      have tl : T.log = pre ++ (x, bit) :: truePath forced R (k bit) := by
        rw [I7]
        simp only [truePath, hf]
        rw [bitR]
      obtain ⟨j2, r1, r2⟩ := ih bit (pubState s1 bit) (pre ++ [(x, bit)]) (m + j1)
        ((hk _).1 hf)
        (Reach.filter
          (fun c : Cand => if c.ans.getD s1.answered (!bit) == bit then s1.st.wt c else 0) q1
          (fun c => by split <;> omega)
          (by
            have e : T.ans.getD s1.answered (!bit) = bit := by
              show (T.log.map (fun p => p.2)).getD s1.answered (!bit) = bit
              rw [tl, ans]
              exact ans_getD _ _ _ _ _
            rw [e]
            simp))
        (by
          intro c hc hw
          dsimp only [pubState] at hw
          by_cases cnd : (c.ans.getD s1.answered (!bit) == bit) = true
          · simp only [cnd, ↓reduceIte] at hw
            obtain ⟨suf, hl, hs⟩ := I1 c hc (Nat.lt_of_lt_of_le hw (q8 c))
            obtain ⟨b, suf', rfl, hs'⟩ := paths_none forced x d k hf suf hs
            have e : c.ans.getD s1.answered (!bit) = b := by
              show (c.log.map (fun p => p.2)).getD s1.answered (!bit) = b
              rw [hl, ans]
              exact ans_getD _ _ _ _ _
            rw [e] at cnd
            have eb : b = bit := by simpa using cnd
            subst eb
            exact ⟨suf', by rw [hl]; simp, hs'⟩
          · simp only [cnd, Bool.false_eq_true, ↓reduceIte] at hw
            exact absurd hw (Nat.lt_irrefl 0))
        (by
          intro y hy
          rw [bitsAt_append]
          by_cases e : y = x
          · subst e
            have p := (I2 y hy).trans (q6 y)
            have pl : (bitsAt pre y).length = d := (hcnt hy).symm
            have sn := prefix_snoc p (by omega) false
            rw [pl, hbit] at sn
            have one : bitsAt [(y, bit)] y = [bit] := by simp [bitsAt]
            rw [one]
            exact sn
          · rw [bitsAt_single_ne x y bit e, List.append_nil]
            exact (I2 y hy).trans (q6 y))
        q4
        (by simp [pubState, ans])
        (fun y wd' hy => ⟨q7 y wd' hy, (I5 y wd' hy).2⟩)
        (by rw [tl]; simp)
      exact ⟨j1 + j2, by rw [← Nat.add_assoc]; exact r1, by omega⟩

include hat hR hrank short in
/-- The simulator's whole walk: at most `3 j` comparisons, where the
number `j` of uncached requests satisfies `2 * (j / 5) ≤ B + n` when
there are at most `2 ^ B` candidates on `n` labels. -/
theorem sim_bound {α : Type} (t : Req α) (cache : Nat → List Bool) (B : Nat)
    (count : ts.length ≤ 2 ^ B)
    (hT : T ∈ ts) (tr : ∀ x, T.word x <+: R x)
    (wf : WF forced H E [] t)
    (hts : ∀ c ∈ ts, c.log ∈ paths forced t)
    (hc : ∀ y, cache y <+: R y)
    (hfc : ∀ y wd, forced y = some wd → cache y = wd ∧ wd.length = H)
    (hlog : T.log = truePath forced R t) :
    ∃ j, (runTree (simAsk ts anchors H forced) t
            { st := { wt := fun _ => 2 ^ E.length, cache := cache }, answered := 0 }).cost lt
          ≤ 3 * j ∧
        2 * (j / 5) ≤ B + E.length := by
  obtain ⟨j, r, c⟩ := run_spec anchors lt rank hat ts H R hR hrank forced E T
    { wt := fun _ => 2 ^ E.length, cache := cache } short hT tr (Nat.le_refl _) t
    { st := { wt := fun _ => 2 ^ E.length, cache := cache }, answered := 0 } [] 0 wf
    Reach.init
    (fun c hc _ => ⟨c.log, by simp, hts c hc⟩)
    (fun y _ => by simp [bitsAt])
    hc rfl hfc (by simpa using hlog)
  rw [Nat.zero_add] at r
  exact ⟨j, c, unit_bound ts Cand.word R H E T B count hT tr short cache _ j r⟩

end

end LinearMatroid.Runnable
