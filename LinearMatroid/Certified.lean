import LinearMatroid.Runnable

/-!
Any strategy can be run safely.

A strategy is an arbitrary comparison tree which ends with a claimed
answer and one witness per label. The runner logs the comparisons it
makes. A checker then validates every witness against the transitive
closure of the log, using rank queries but no further comparison. If the
check fails the verified pivot solver is run instead.

`certified_correct` holds for every strategy. So an unverified
predictor, a randomised set-maxima routine or a hand-written heuristic
can be plugged in and can only affect the number of comparisons.
-/
namespace LinearMatroid.Runnable

/-- `(a, b)` records that `a` is cheaper than `b`. -/
abbrev Fact := Nat × Nat

inductive Strat where
  | ask (a b : Nat) (k : Bool → Strat)
  | done (bit : Nat → Bool) (wit : Nat → List Nat)

/-- Run a strategy, returning the claim, the log and the number of
comparisons. Asking a label against itself is free and answers false. -/
def exec (lt : Nat → Nat → Bool) :
    Strat → List Fact → Nat → (Nat → Bool) × (Nat → List Nat) × List Fact × Nat
  | .ask a b k, facts, c =>
    if a = b then exec lt (k false) facts c
    else if lt a b then exec lt (k true) ((a, b) :: facts) (c + 1)
    else exec lt (k false) ((b, a) :: facts) (c + 1)
  | .done bit wit, facts, c => (bit, wit, facts, c)

/-- One sweep of the log: add the dearer end of every fact whose
cheaper end is already present. -/
def sweep (facts : List Fact) (S : List Nat) : List Nat :=
  facts.foldl (fun S f => if S.contains f.1 && !S.contains f.2 then f.2 :: S else S) S

def above (facts : List Fact) (a : Nat) : Nat → List Nat
  | 0 => (facts.filter (fun f => f.1 == a)).map (fun f => f.2)
  | k + 1 => sweep facts (above facts a k)

/-- `a` is cheaper than `b` by a chain of logged comparisons. -/
def knows (facts : List Fact) (a b : Nat) : Bool :=
  (above facts a facts.length).contains b

/-- A loser is spanned by labels known to be cheaper. -/
def okLose (r : List Nat → Nat) (facts : List Fact) (E : List Nat) (x : Nat)
    (Y : List Nat) : Bool :=
  Y.all (fun y => E.contains y && knows facts y x) && !gain r Y x

/-- A winner is not spanned even by all labels not known to be dearer. -/
def okWin (r : List Nat → Nat) (facts : List Fact) (E : List Nat) (x : Nat)
    (Z : List Nat) : Bool :=
  Z.all (fun z => knows facts x z) &&
    gain r (E.filter (fun y => y != x && !Z.contains y)) x

def checkOne (r : List Nat → Nat) (facts : List Fact) (E : List Nat)
    (bit : Nat → Bool) (wit : Nat → List Nat) (x : Nat) : Bool :=
  if bit x then okWin r facts E x (wit x) else okLose r facts E x (wit x)

def certified (r : List Nat → Nat) (lt : Nat → Nat → Bool) (pick : List Nat → Nat)
    (E : List Nat) (s : Strat) : List Nat × Nat :=
  let out := exec lt s [] 0
  if E.all (fun x => checkOne r out.2.2.1 E out.1 out.2.1 x) then
    (E.filter out.1, out.2.2.2)
  else
    let f := run r lt pick E
    (f.1, out.2.2.2 + f.2)

variable {r : List Nat → Nat} {w : Nat → Nat}

def Sound (w : Nat → Nat) (facts : List Fact) : Prop :=
  ∀ f, f ∈ facts → w f.1 < w f.2

theorem exec_sound {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (inj : ∀ a b, w a = w b → a = b) :
    ∀ (s : Strat) (facts : List Fact) (c : Nat), Sound w facts →
      Sound w (exec lt s facts c).2.2.1 := by
  intro s
  induction s with
  | done bit wit => intro facts c h; exact h
  | ask a b k ih =>
    intro facts c h
    unfold exec
    by_cases e : a = b
    · simp only [e, ite_true]; exact ih false facts c h
    · simp only [e, ite_false]
      by_cases l : lt a b = true
      · simp only [l, ite_true]
        refine ih true _ _ ?_
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · simpa [ord] using l
        · exact h f hf
      · simp only [l]
        refine ih false _ _ ?_
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · have h1 : ¬ w a < w b := by simpa [ord] using l
          have h2 : w a ≠ w b := fun h => e (inj a b h)
          show w b < w a
          omega
        · exact h f hf

theorem sweep_sound (a : Nat) (all : List Fact) (hall : Sound w all) :
    ∀ (facts : List Fact) (S : List Nat), (∀ f, f ∈ facts → f ∈ all) →
      (∀ s, s ∈ S → w a < w s) → ∀ s, s ∈ sweep facts S → w a < w s := by
  intro facts
  induction facts with
  | nil => intro S _ hS s hs; exact hS s hs
  | cons f facts ih =>
    intro S hsub hS
    unfold sweep
    rw [List.foldl_cons]
    refine ih _ (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) ?_
    intro s hs
    by_cases c : (S.contains f.1 && !S.contains f.2) = true
    · simp only [c, ite_true] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · have h1 : f.1 ∈ S := by
          have := (Bool.and_eq_true _ _).mp c
          simpa using this.1
        have := hS f.1 h1
        have := hall f (hsub f List.mem_cons_self)
        omega
      · exact hS s hs
    · simp only [c] at hs
      exact hS s hs

theorem above_sound (a : Nat) (facts : List Fact) (h : Sound w facts) :
    ∀ k s, s ∈ above facts a k → w a < w s := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [above, List.mem_map, List.mem_filter] at hs
    obtain ⟨f, ⟨hf, hfa⟩, rfl⟩ := hs
    have := h f hf
    have e : f.1 = a := by simpa using hfa
    rw [← e]; exact this
  | succ k ih =>
    intro s hs
    exact sweep_sound a facts h facts _ (fun f hf => hf) ih s hs

theorem knows_sound {facts : List Fact} (h : Sound w facts) {a b : Nat}
    (hk : knows facts a b = true) : w a < w b := by
  unfold knows at hk
  exact above_sound a facts h _ b (by simpa using hk)

theorem lose_sound (law : Lawful r) {facts : List Fact} (h : Sound w facts)
    {E : List Nat} {x : Nat} {Y : List Nat} (ok : okLose r facts E x Y = true) :
    ¬ Wins r w [] E x := by
  unfold okLose at ok
  have ok' := (Bool.and_eq_true _ _).mp ok
  have hY := List.all_eq_true.mp ok'.1
  have hg : gain r Y x = false := by simpa using ok'.2
  have d := law.diminish x Y (below w E x ++ []) (by
    intro y hy
    have h1 := (Bool.and_eq_true _ _).mp (hY y hy)
    have h2 : y ∈ E := by simpa using h1.1
    have h3 := knows_sound h h1.2
    simp [below, List.mem_filter, h2, h3])
  have s := law.step x Y
  unfold Wins
  simp only [gain, decide_eq_false_iff_not, decide_eq_true_eq] at hg ⊢
  omega

theorem win_sound (law : Lawful r) {facts : List Fact} (h : Sound w facts)
    {E : List Nat} {x : Nat} {Z : List Nat} (ok : okWin r facts E x Z = true) :
    Wins r w [] E x := by
  unfold okWin at ok
  have ok' := (Bool.and_eq_true _ _).mp ok
  have hZ := List.all_eq_true.mp ok'.1
  have hg := ok'.2
  have d := law.diminish x (below w E x ++ [])
    (E.filter (fun y => y != x && !Z.contains y)) (by
    intro y hy
    simp only [below, List.append_nil, List.mem_filter, decide_eq_true_eq] at hy
    refine List.mem_filter.mpr ⟨hy.1, ?_⟩
    have h1 : y ≠ x := fun e => by rw [e] at hy; omega
    have h2 : y ∉ Z := fun hc => by
      have := knows_sound h (hZ y hc)
      omega
    simp [h1, h2])
  unfold Wins
  simp only [gain, decide_eq_true_eq] at hg ⊢
  omega

/-- Whatever the strategy does, the answer is the greedy optimum. -/
theorem certified_correct (law : Lawful r) {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (inj : ∀ a b, w a = w b → a = b)
    (pick : List Nat → Nat) (E : List Nat) (nd : E.Nodup) (s : Strat) (x : Nat) :
    x ∈ (certified r lt pick E s).1 ↔ (x ∈ E ∧ Wins r w [] E x) := by
  unfold certified
  have snd := exec_sound ord inj s [] 0 (fun f hf => by simp at hf)
  generalize exec lt s [] 0 = out at snd
  by_cases c : (E.all fun x => checkOne r out.2.2.1 E out.1 out.2.1 x) = true
  · simp only [c, ite_true, List.mem_filter]
    have hall := List.all_eq_true.mp c
    constructor
    · rintro ⟨hx, hb⟩
      have := hall x hx
      simp only [checkOne, hb, ite_true] at this
      exact ⟨hx, win_sound law snd this⟩
    · rintro ⟨hx, hw⟩
      refine ⟨hx, ?_⟩
      by_cases hb : out.1 x = true
      · exact hb
      · have := hall x hx
        simp only [checkOne, hb] at this
        exact absurd hw (lose_sound law snd this)
  · simp only [c]
    exact run_correct law ord pick E nd (fun a _ b _ => inj a b) x

end LinearMatroid.Runnable
