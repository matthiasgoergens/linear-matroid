/-
The discount simulator of SPLIT_CODE.md, as an abstract machine.

Candidates are the elements of a list `ts`.  Candidate `c` prescribes,
for each label `x`, the prefix `word c x` of the word of `x` that the
client reads when `c` is the transcript.  The state holds one weight
per candidate (zero means dropped) and one cached prefix per label.

An uncached request for `x` walks from the cached prefix to a node `q`,
tests whether the actual word `R x` passes through `q`, and then drops
or halves weights as in the note.  The theorems say

* each such step leaves at most three quarters of the total weight,
* the true candidate `T` is never dropped and is halved at most once
  per label,

and hence, after `m` uncached requests on `n` labels,

    4^m * (w₀ T / 2^n) ≤ 3^m * W₀.

With `2^n` units on each of at most `2^B` candidates this is
`4^m ≤ 3^m * 2^(B+n)` and therefore `2 * (m / 5) ≤ B + n`.

The premise of an uncached step is the continuation property: every
candidate that still has weight prescribes a word for `x` that strictly
extends the cache.  It is a hypothesis here, not a theorem.
-/

namespace LinearMatroid.Discount

/-! ### Sums over the candidate list -/

def tot {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | c :: cs => f c + tot f cs

theorem tot_two {α : Type} (f g h : α → Nat) (ts : List α)
    (p : ∀ c ∈ ts, 2 * f c ≤ g c + h c) : 2 * tot f ts ≤ tot g ts + tot h ts := by
  induction ts with
  | nil => simp [tot]
  | cons c cs ih =>
    have a := p c (by simp)
    have b := ih (fun d hd => p d (by simp [hd]))
    simp only [tot]
    omega

theorem tot_add {α : Type} (f g h : α → Nat) (ts : List α)
    (p : ∀ c ∈ ts, f c = g c + h c) : tot f ts = tot g ts + tot h ts := by
  induction ts with
  | nil => simp [tot]
  | cons c cs ih =>
    have a := p c (by simp)
    have b := ih (fun d hd => p d (by simp [hd]))
    simp only [tot]
    omega

theorem tot_le {α : Type} (f g : α → Nat) (ts : List α)
    (p : ∀ c ∈ ts, f c ≤ g c) : tot f ts ≤ tot g ts := by
  induction ts with
  | nil => simp [tot]
  | cons c cs ih =>
    have a := p c (by simp)
    have b := ih (fun d hd => p d (by simp [hd]))
    simp only [tot]
    omega

theorem tot_congr {α : Type} (f g : α → Nat) (ts : List α)
    (p : ∀ c ∈ ts, f c = g c) : tot f ts = tot g ts :=
  Nat.le_antisymm (tot_le f g ts (fun c hc => Nat.le_of_eq (p c hc)))
    (tot_le g f ts (fun c hc => Nat.le_of_eq (p c hc).symm))

theorem tot_zero {α : Type} (f : α → Nat) (ts : List α)
    (p : ∀ c ∈ ts, f c = 0) : tot f ts = 0 := by
  induction ts with
  | nil => simp [tot]
  | cons c cs ih =>
    have a := p c (by simp)
    have b := ih (fun d hd => p d (by simp [hd]))
    simp only [tot]
    omega

theorem mem_le {α : Type} (f : α → Nat) (ts : List α) (c : α) (hc : c ∈ ts) :
    f c ≤ tot f ts := by
  induction ts with
  | nil => simp at hc
  | cons d ds ih =>
    simp only [tot]
    rcases List.mem_cons.mp hc with e | e
    · subst e
      omega
    · have := ih e
      omega

theorem tot_const {α : Type} (k : Nat) (ts : List α) :
    tot (fun _ => k) ts = ts.length * k := by
  induction ts with
  | nil => simp [tot]
  | cons c cs ih =>
    simp only [tot, List.length_cons, Nat.succ_mul, ih]
    omega

/-! ### Counting labels -/

theorem filter_mono (p q : Nat → Bool) (E : List Nat) (h : ∀ y, p y = true → q y = true) :
    (E.filter p).length ≤ (E.filter q).length := by
  induction E with
  | nil => simp
  | cons y ys ih =>
    cases hp : p y <;> cases hq : q y
    · simp [hp, hq, ih]
    · simp [hp, hq]
      omega
    · have := h y hp
      rw [hq] at this
      cases this
    · simp [hp, hq, ih]

theorem filter_strict (p q : Nat → Bool) (E : List Nat) (h : ∀ y, p y = true → q y = true)
    (x : Nat) (hx : x ∈ E) (a : p x = false) (b : q x = true) :
    (E.filter p).length + 1 ≤ (E.filter q).length := by
  induction E with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e | e
    · subst e
      have m := filter_mono p q ys h
      simp [a, b, m]
    · have i := ih e
      cases hp : p y <;> cases hq : q y
      · simp [hp, hq, i]
      · simp [hp, hq]
        omega
      · have := h y hp
        rw [hq] at this
        cases this
      · simp [hp, hq]
        omega

/-! ### Prefixes -/

/-- `u` is a proper prefix of `w`. -/
def Strict (u w : List Bool) : Prop := u <+: w ∧ u.length < w.length

instance (u w : List Bool) : Decidable (Strict u w) := by
  unfold Strict
  infer_instance

theorem child_iff (u w : List Bool) :
    Strict u w ↔ (u ++ [false] <+: w ∨ u ++ [true] <+: w) := by
  constructor
  · rintro ⟨⟨t, rfl⟩, hl⟩
    cases t with
    | nil => simp at hl
    | cons b t =>
      cases b
      · exact Or.inl ⟨t, by simp⟩
      · exact Or.inr ⟨t, by simp⟩
  · intro h
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨⟨false :: t, by simp⟩, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · refine ⟨⟨true :: t, by simp⟩, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem child_excl (u w : List Bool) : ¬ (u ++ [false] <+: w ∧ u ++ [true] <+: w) := by
  rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have e : u ++ [false] ++ s = u ++ [true] ++ t := hs.trans ht.symm
  simp at e

/-- Two prefixes of the same word: one is a proper extension of the
other, or the other way round weakly. -/
theorem comparable (q w r : List Bool) (a : q <+: r) (b : w <+: r) :
    Strict q w ∨ w <+: q := by
  by_cases l : w.length ≤ q.length
  · exact Or.inr (List.prefix_of_prefix_length_le b a l)
  · exact Or.inl ⟨List.prefix_of_prefix_length_le a b (by omega), by omega⟩

/-! ### Masses and the walk -/

section Machine

variable {α : Type} (ts : List α) (word : α → Nat → List Bool)

/-- Weight of candidates whose word for `x` passes through `u`. -/
def below (wt : α → Nat) (x : Nat) (u : List Bool) : Nat :=
  tot (fun c => if u <+: word c x then wt c else 0) ts

/-- Weight of candidates whose word for `x` strictly continues below `u`. -/
def strictBelow (wt : α → Nat) (x : Nat) (u : List Bool) : Nat :=
  tot (fun c => if Strict u (word c x) then wt c else 0) ts

theorem child_mass (wt : α → Nat) (x : Nat) (u : List Bool) :
    strictBelow ts word wt x u
      = below ts word wt x (u ++ [false]) + below ts word wt x (u ++ [true]) := by
  apply tot_add
  intro c _
  have i := child_iff u (word c x)
  have e := child_excl u (word c x)
  by_cases a : u ++ [false] <+: word c x <;> by_cases b : u ++ [true] <+: word c x
  · exact absurd ⟨a, b⟩ e
  · have s : Strict u (word c x) := i.mpr (Or.inl a)
    simp [a, b, s]
  · have s : Strict u (word c x) := i.mpr (Or.inr b)
    simp [a, b, s]
  · have s : ¬ Strict u (word c x) := fun s => (i.mp s).elim a b
    simp [a, b, s]

theorem deep (wt : α → Nat) (x H : Nat) (short : ∀ c ∈ ts, (word c x).length ≤ H)
    (u : List Bool) (hu : H ≤ u.length) : strictBelow ts word wt x u = 0 := by
  apply tot_zero
  intro c hc
  have s : ¬ Strict u (word c x) := fun s => by
    have := s.2
    have := short c hc
    omega
  simp [s]

/-- Follow the heavier child while more than half the weight strictly
continues. -/
def walk (wt : α → Nat) (x W : Nat) : Nat → List Bool → List Bool
  | 0, u => u
  | fuel + 1, u =>
    if W < 2 * strictBelow ts word wt x u then
      walk wt x W fuel
        (if below ts word wt x (u ++ [false]) < below ts word wt x (u ++ [true])
          then u ++ [true] else u ++ [false])
    else u

theorem walk_stop (wt : α → Nat) (x W fuel : Nat) (u : List Bool)
    (h : ¬ W < 2 * strictBelow ts word wt x u) : walk ts word wt x W fuel u = u := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [walk, h]

theorem walk_spec (wt : α → Nat) (x W H : Nat)
    (short : ∀ c ∈ ts, (word c x).length ≤ H) :
    ∀ fuel u, H ≤ fuel + u.length →
      2 * strictBelow ts word wt x (walk ts word wt x W fuel u) ≤ W ∧
      u <+: walk ts word wt x W fuel u ∧
      (W < 2 * strictBelow ts word wt x u →
        u.length < (walk ts word wt x W fuel u).length ∧
        W < 4 * below ts word wt x (walk ts word wt x W fuel u)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hu
    have z := deep ts word wt x H short u (by omega)
    simp only [walk]
    exact ⟨by omega, List.prefix_refl _, fun h => by omega⟩
  | succ fuel ih =>
    intro u hu
    by_cases h : W < 2 * strictBelow ts word wt x u
    · have main : ∀ b : Bool,
          strictBelow ts word wt x u ≤ 2 * below ts word wt x (u ++ [b]) →
          2 * strictBelow ts word wt x (walk ts word wt x W fuel (u ++ [b])) ≤ W ∧
          u <+: walk ts word wt x W fuel (u ++ [b]) ∧
          (W < 2 * strictBelow ts word wt x u →
            u.length < (walk ts word wt x W fuel (u ++ [b])).length ∧
            W < 4 * below ts word wt x (walk ts word wt x W fuel (u ++ [b]))) := by
        intro b heavy
        obtain ⟨a1, a2, a3⟩ := ih (u ++ [b]) (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)
        have l := a2.length_le
        simp only [List.length_append, List.length_cons, List.length_nil] at l
        refine ⟨a1, (List.prefix_append u [b]).trans a2, fun _ => ⟨by omega, ?_⟩⟩
        by_cases k : W < 2 * strictBelow ts word wt x (u ++ [b])
        · exact (a3 k).2
        · rw [walk_stop ts word wt x W fuel (u ++ [b]) k]
          omega
      have cm := child_mass ts word wt x u
      simp only [walk, h, ↓reduceIte]
      by_cases g : below ts word wt x (u ++ [false]) < below ts word wt x (u ++ [true])
      · simp only [g, ↓reduceIte]
        obtain ⟨m1, m2, m3⟩ := main true (by omega)
        exact ⟨m1, m2, fun _ => m3 h⟩
      · simp only [g, ↓reduceIte]
        obtain ⟨m1, m2, m3⟩ := main false (by omega)
        exact ⟨m1, m2, fun _ => m3 h⟩
    · rw [walk_stop ts word wt x W (fuel + 1) u h]
      exact ⟨by omega, List.prefix_refl _, fun k => absurd k h⟩

theorem walk_len (wt : α → Nat) (x W H : Nat)
    (short : ∀ c ∈ ts, (word c x).length ≤ H) :
    ∀ fuel u, u.length ≤ H → (walk ts word wt x W fuel u).length ≤ H := by
  intro fuel
  induction fuel with
  | zero => intro u hu; exact hu
  | succ fuel ih =>
    intro u hu
    by_cases h : W < 2 * strictBelow ts word wt x u
    · have lt : u.length < H := by
        by_cases l : u.length < H
        · exact l
        · have := deep ts word wt x H short u (by omega)
          omega
      simp only [walk, h, ↓reduceIte]
      split <;> apply ih <;> simp only [List.length_append, List.length_cons, List.length_nil] <;>
        omega
    · rw [walk_stop ts word wt x W (fuel + 1) u h]
      exact hu

/-! ### One uncached request -/

structure St (α : Type) where
  wt : α → Nat
  cache : Nat → List Bool

def setAt (cache : Nat → List Bool) (x : Nat) (v : List Bool) : Nat → List Bool :=
  fun y => if y = x then v else cache y

/-- The node tested for label `x`. -/
def target (H : Nat) (s : St α) (x : Nat) : List Bool :=
  walk ts word s.wt x (tot s.wt ts) H (s.cache x)

/-- Hit: keep what strictly continues below `q`, halve what stops at
`q` or above, drop the rest. -/
def hitWt (s : St α) (x : Nat) (q : List Bool) : α → Nat :=
  fun c => if Strict q (word c x) then s.wt c
    else if word c x <+: q then s.wt c / 2 else 0

/-- Miss: drop everything that reaches `q`. -/
def missWt (s : St α) (x : Nat) (q : List Bool) : α → Nat :=
  fun c => if q <+: word c x then 0 else s.wt c

variable (R : Nat → List Bool) (H : Nat)

/-- An uncached request for label `x`.  On a miss the cache grows by
one bit `b`, which the caller buys separately. -/
def step (s : St α) (x : Nat) (b : Bool) : St α :=
  if target ts word H s x <+: R x then
    { wt := hitWt word s x (target ts word H s x)
      cache := setAt s.cache x (target ts word H s x) }
  else
    { wt := missWt word s x (target ts word H s x)
      cache := setAt s.cache x (s.cache x ++ [b]) }

/-- The same step with the outcome of the test supplied by the caller.
An executable buys `hit` with comparisons instead of reading `R`. -/
def stepWith (hit : Bool) (s : St α) (x : Nat) (b : Bool) : St α :=
  if hit then
    { wt := hitWt word s x (target ts word H s x)
      cache := setAt s.cache x (target ts word H s x) }
  else
    { wt := missWt word s x (target ts word H s x)
      cache := setAt s.cache x (s.cache x ++ [b]) }

theorem step_eq (s : St α) (x : Nat) (b : Bool) :
    step ts word R H s x b
      = stepWith ts word H (decide (target ts word H s x <+: R x)) s x b := by
  unfold step stepWith
  by_cases h : target ts word H s x <+: R x <;> simp [h]

theorem hit_le (s : St α) (x : Nat) (q : List Bool) (c : α) : hitWt word s x q c ≤ s.wt c := by
  unfold hitWt
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.div_le_self _ _
    · exact Nat.zero_le _

theorem miss_le (s : St α) (x : Nat) (q : List Bool) (c : α) : missWt word s x q c ≤ s.wt c := by
  unfold missWt
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem step_le (s : St α) (x : Nat) (b : Bool) (c : α) :
    (step ts word R H s x b).wt c ≤ s.wt c := by
  unfold step
  split
  · exact hit_le word s x _ c
  · exact miss_le word s x _ c

/-- Every uncached request leaves at most three quarters of the weight. -/
theorem step_mass (s : St α) (x : Nat) (b : Bool)
    (short : ∀ c ∈ ts, (word c x).length ≤ H)
    (cont : ∀ c ∈ ts, 0 < s.wt c → Strict (s.cache x) (word c x)) :
    4 * tot (step ts word R H s x b).wt ts ≤ 3 * tot s.wt ts := by
  have le := tot_le (step ts word R H s x b).wt s.wt ts
    (fun c _ => step_le ts word R H s x b c)
  have all : strictBelow ts word s.wt x (s.cache x) = tot s.wt ts := by
    apply tot_congr
    intro c hc
    by_cases z : s.wt c = 0
    · simp [z]
    · have := cont c hc (by omega)
      simp [this]
  by_cases pos : tot s.wt ts = 0
  · omega
  · obtain ⟨a1, _, a3⟩ := walk_spec ts word s.wt x (tot s.wt ts) H short H (s.cache x) (by omega)
    have a4 := (a3 (by omega)).2
    unfold step
    split
    · have two := tot_two (hitWt word s x (target ts word H s x)) s.wt
        (fun c => if Strict (target ts word H s x) (word c x) then s.wt c else 0) ts
        (fun c _ => by
          unfold hitWt
          split
          · omega
          · split <;> omega)
      show 4 * tot (hitWt word s x (target ts word H s x)) ts ≤ 3 * tot s.wt ts
      unfold strictBelow target at *
      omega
    · have sum := tot_add s.wt (missWt word s x (target ts word H s x))
        (fun c => if target ts word H s x <+: word c x then s.wt c else 0) ts
        (fun c _ => by
          unfold missWt
          split <;> omega)
      show 4 * tot (missWt word s x (target ts word H s x)) ts ≤ 3 * tot s.wt ts
      unfold below target at *
      omega

/-- With the continuation property and some weight left, the tested
node is a strict descendant of the cache, within the height. -/
theorem target_spec (s : St α) (x : Nat)
    (short : ∀ c ∈ ts, (word c x).length ≤ H)
    (cont : ∀ c ∈ ts, 0 < s.wt c → Strict (s.cache x) (word c x))
    (pos : 0 < tot s.wt ts) (hv : (s.cache x).length ≤ H) :
    s.cache x <+: target ts word H s x ∧
    (s.cache x).length < (target ts word H s x).length ∧
    (target ts word H s x).length ≤ H := by
  have all : strictBelow ts word s.wt x (s.cache x) = tot s.wt ts := by
    apply tot_congr
    intro c hc
    by_cases z : s.wt c = 0
    · simp [z]
    · have := cont c hc (by omega)
      simp [this]
  obtain ⟨_, a2, a3⟩ := walk_spec ts word s.wt x (tot s.wt ts) H short H (s.cache x) (by omega)
  exact ⟨a2, (a3 (by omega)).1, walk_len ts word s.wt x (tot s.wt ts) H short H _ hv⟩

/-! ### The true candidate -/

variable (E : List Nat) (T : α)

/-- Number of labels whose cache already covers everything the true
transcript reads. -/
def cov (cache : Nat → List Bool) : Nat :=
  (E.filter (fun y => decide (word T y <+: cache y))).length

theorem cov_le (cache : Nat → List Bool) : cov word E T cache ≤ E.length :=
  List.length_filter_le _ _

theorem grow (s : St α) (x : Nat) (b : Bool) (short : ∀ c ∈ ts, (word c x).length ≤ H) (y : Nat) :
    s.cache y <+: (step ts word R H s x b).cache y := by
  obtain ⟨_, a2, _⟩ := walk_spec ts word s.wt x (tot s.wt ts) H short H (s.cache x) (by omega)
  unfold step
  split
  · show s.cache y <+: setAt s.cache x (target ts word H s x) y
    unfold setAt
    split
    · rename_i e
      subst e
      exact a2
    · exact List.prefix_refl _
  · show s.cache y <+: setAt s.cache x (s.cache x ++ [b]) y
    unfold setAt
    split
    · rename_i e
      subst e
      exact List.prefix_append _ _
    · exact List.prefix_refl _

/-- The true candidate is never dropped, and a halving covers a label
that was not covered before. -/
theorem step_truth (s : St α) (x : Nat) (b : Bool) (w0 : Nat)
    (tr : word T x <+: R x) (hx : x ∈ E)
    (short : ∀ c ∈ ts, (word c x).length ≤ H)
    (cont : 0 < s.wt T → Strict (s.cache x) (word T x))
    (inv : w0 / 2 ^ cov word E T s.cache ≤ s.wt T) :
    w0 / 2 ^ cov word E T (step ts word R H s x b).cache ≤ (step ts word R H s x b).wt T := by
  have g := grow ts word R H s x b short
  have mono : cov word E T s.cache ≤ cov word E T (step ts word R H s x b).cache := by
    apply filter_mono
    intro y hy
    simp only [decide_eq_true_eq] at hy ⊢
    exact hy.trans (g y)
  have down : w0 / 2 ^ cov word E T (step ts word R H s x b).cache
      ≤ w0 / 2 ^ cov word E T s.cache :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) mono) (Nat.two_pow_pos _)
  by_cases hit : target ts word H s x <+: R x
  · have wtEq : (step ts word R H s x b).wt T = hitWt word s x (target ts word H s x) T := by
      unfold step
      simp only [hit, ↓reduceIte]
    have cacheEq : (step ts word R H s x b).cache x = target ts word H s x := by
      unfold step
      simp [hit, setAt]
    rcases comparable _ _ _ hit tr with st | stop
    · rw [wtEq]
      unfold hitWt
      simp only [st, ↓reduceIte]
      omega
    · by_cases z : s.wt T = 0
      · have := step_le ts word R H s x b T
        omega
      · have c := cont (by omega)
        have nst : ¬ Strict (target ts word H s x) (word T x) := fun st => by
          have := stop.length_le
          have := st.2
          omega
        have strict : cov word E T s.cache + 1 ≤ cov word E T (step ts word R H s x b).cache := by
          apply filter_strict _ _ E _ x hx
          · simp only [decide_eq_false_iff_not]
            intro p
            have := p.length_le
            have := c.2
            omega
          · simp only [decide_eq_true_eq]
            rw [cacheEq]
            exact stop
          · intro y hy
            simp only [decide_eq_true_eq] at hy ⊢
            exact hy.trans (g y)
        have d1 : w0 / 2 ^ cov word E T (step ts word R H s x b).cache
            ≤ w0 / 2 ^ (cov word E T s.cache + 1) :=
          Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) strict) (Nat.two_pow_pos _)
        have d2 : w0 / 2 ^ (cov word E T s.cache + 1) = w0 / 2 ^ cov word E T s.cache / 2 := by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        rw [wtEq]
        unfold hitWt
        simp only [nst, stop, ↓reduceIte]
        omega
  · have wtEq : (step ts word R H s x b).wt T = s.wt T := by
      have np : ¬ target ts word H s x <+: word T x := fun p => hit (p.trans tr)
      unfold step
      simp only [hit, ↓reduceIte]
      show missWt word s x (target ts word H s x) T = s.wt T
      unfold missWt
      simp only [np, ↓reduceIte]
    omega

/-! ### Runs -/

/-- States reachable from `s₀`, with the number of uncached requests.
`filter` models dropping candidates that contradict a public answer. -/
inductive Reach (s₀ : St α) : St α → Nat → Prop
  | init : Reach s₀ s₀ 0
  | filter {s : St α} {m : Nat} (wt' : α → Nat) : Reach s₀ s m →
      (∀ c, wt' c ≤ s.wt c) → wt' T = s.wt T → Reach s₀ ⟨wt', s.cache⟩ m
  | ask {s : St α} {m : Nat} (x : Nat) (b : Bool) : Reach s₀ s m → x ∈ E →
      (∀ c ∈ ts, 0 < s.wt c → Strict (s.cache x) (word c x)) →
      Reach s₀ (step ts word R H s x b) (m + 1)

theorem invariant (hT : T ∈ ts) (tr : ∀ x, word T x <+: R x)
    (short : ∀ c ∈ ts, ∀ x, (word c x).length ≤ H)
    (s₀ s : St α) (m : Nat) (h : Reach ts word R H E T s₀ s m) :
    4 ^ m * tot s.wt ts ≤ 3 ^ m * tot s₀.wt ts ∧
    s₀.wt T / 2 ^ cov word E T s.cache ≤ s.wt T := by
  induction h with
  | init => exact ⟨by simp, Nat.div_le_self _ _⟩
  | filter wt' _ le eq ih =>
    refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (tot_le _ _ ts (fun c _ => le c))) ih.1, ?_⟩
    show _ ≤ wt' T
    rw [eq]
    exact ih.2
  | @ask s m x b _ hx cont ih =>
    have st := step_mass ts word R H s x b (fun c hc => short c hc x) cont
    refine ⟨?_, step_truth ts word R H E T s x b _ (tr x) hx (fun c hc => short c hc x)
      (cont T hT) ih.2⟩
    calc 4 ^ (m + 1) * tot (step ts word R H s x b).wt ts
        = 4 ^ m * (4 * tot (step ts word R H s x b).wt ts) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 4 ^ m * (3 * tot s.wt ts) := Nat.mul_le_mul_left _ st
      _ = 3 * (4 ^ m * tot s.wt ts) := Nat.mul_left_comm _ _ _
      _ ≤ 3 * (3 ^ m * tot s₀.wt ts) := Nat.mul_le_mul_left _ ih.1
      _ = 3 ^ (m + 1) * tot s₀.wt ts := by
          rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]

/-- After `m` uncached requests the true candidate still holds at least
its initial weight divided by `2^n`, out of at most `(3/4)^m` of the
initial total. -/
theorem discount (hT : T ∈ ts) (tr : ∀ x, word T x <+: R x)
    (short : ∀ c ∈ ts, ∀ x, (word c x).length ≤ H)
    (s₀ s : St α) (m : Nat) (h : Reach ts word R H E T s₀ s m) :
    4 ^ m * (s₀.wt T / 2 ^ E.length) ≤ 3 ^ m * tot s₀.wt ts := by
  obtain ⟨a, b⟩ := invariant ts word R H E T hT tr short s₀ s m h
  have c : s₀.wt T / 2 ^ E.length ≤ s₀.wt T / 2 ^ cov word E T s.cache :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (cov_le word E T s.cache))
      (Nat.two_pow_pos _)
  have d := mem_le s.wt ts T hT
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans c (Nat.le_trans b d))) a

end Machine

/-! ### Removing the logarithm -/

theorem five (j : Nat) : 4 ^ j * 3 ^ (5 * j) ≤ 4 ^ (5 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e3 : (3 : Nat) ^ (5 * (j + 1)) = 3 ^ (5 * j) * 243 := by
      rw [Nat.mul_succ, Nat.pow_add]
    have e4 : (4 : Nat) ^ (5 * (j + 1)) = 4 ^ (5 * j) * 1024 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [e3, e4, Nat.pow_succ, Nat.mul_mul_mul_comm]
    have : 4 ^ j * 3 ^ (5 * j) * (4 * 243) ≤ 4 ^ (5 * j) * 1024 :=
      Nat.mul_le_mul ih (by decide)
    exact this

/-- `(4/3)^5 > 4`, so `4^m ≤ 3^m * 2^k` allows at most about `5k/2` steps. -/
theorem linear (m k : Nat) (h : 4 ^ m ≤ 3 ^ m * 2 ^ k) : 2 * (m / 5) ≤ k := by
  obtain ⟨r, hr⟩ : ∃ r, m = 5 * (m / 5) + r := ⟨m - 5 * (m / 5), by omega⟩
  generalize m / 5 = j at hr
  have a : 4 ^ j * 3 ^ m ≤ 4 ^ m := by
    rw [hr, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (five j) (Nat.pow_le_pow_left (by decide) r)
  have b : 4 ^ j * 3 ^ m ≤ 2 ^ k * 3 ^ m := by
    rw [Nat.mul_comm (2 ^ k)]
    exact Nat.le_trans a h
  have c : 4 ^ j ≤ 2 ^ k := Nat.le_of_mul_le_mul_right b (Nat.pow_pos (by decide))
  have d : (4 : Nat) ^ j = 2 ^ (2 * j) := by
    rw [Nat.pow_mul]
  rw [d] at c
  exact (Nat.pow_le_pow_iff_right (by decide)).mp c

/-- Unit masses, scaled by `2^n`.  With at most `2^B` candidates the
number `m` of uncached requests satisfies `2 * (m / 5) ≤ B + n`. -/
theorem unit_bound {α : Type} (ts : List α) (word : α → Nat → List Bool)
    (R : Nat → List Bool) (H : Nat) (E : List Nat) (T : α) (B : Nat)
    (count : ts.length ≤ 2 ^ B)
    (hT : T ∈ ts) (tr : ∀ x, word T x <+: R x)
    (short : ∀ c ∈ ts, ∀ x, (word c x).length ≤ H)
    (cache : Nat → List Bool) (s : St α) (m : Nat)
    (h : Reach ts word R H E T ⟨fun _ => 2 ^ E.length, cache⟩ s m) :
    2 * (m / 5) ≤ B + E.length := by
  have a := discount ts word R H E T hT tr short _ s m h
  simp only [tot_const, Nat.div_self (Nat.two_pow_pos E.length), Nat.mul_one] at a
  apply linear
  rw [Nat.pow_add]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ count))

end LinearMatroid.Discount
