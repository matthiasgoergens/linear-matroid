import Std

/-!
An executable solver with a machine-checked correctness proof.

The matroid is a rank oracle on lists read as sets. Weights are only
reached through a comparison oracle. The solver recurses on a pivot:
cheaper elements are solved in the restriction, dearer elements after
contracting the cheap side. Before each split, loops and coloops of the
current minor are decided without any comparison.

`solve_correct` holds for every pivot rule, so a randomised rule gives a
Las Vegas algorithm and a fixed rule a deterministic one. Nothing here
bounds the number of comparisons; the second component of the result
only counts them.
-/
namespace LinearMatroid.Runnable

/-- Rank laws in local form: set extensionality, unit marginals and
diminishing returns. -/
structure Lawful (r : List Nat → Nat) : Prop where
  ext : ∀ A B : List Nat, (∀ x, x ∈ A ↔ x ∈ B) → r A = r B
  step : ∀ (x : Nat) (A : List Nat), r A ≤ r (x :: A) ∧ r (x :: A) ≤ r A + 1
  diminish : ∀ (x : Nat) (A B : List Nat), (∀ y, y ∈ A → y ∈ B) →
    r (x :: B) + r A ≤ r (x :: A) + r B

def gain (r : List Nat → Nat) (A : List Nat) (x : Nat) : Bool :=
  decide (r A < r (x :: A))

def below (w : Nat → Nat) (xs : List Nat) (x : Nat) : List Nat :=
  xs.filter (fun y => decide (w y < w x))

/-- The greedy characterisation of the optimum of `(M / C) | xs`:
an element is kept exactly when the cheaper ones do not span it. -/
def Wins (r : List Nat → Nat) (w : Nat → Nat) (C xs : List Nat) (x : Nat) : Prop :=
  gain r (below w xs x ++ C) x = true

def isColoop (r : List Nat → Nat) (C ys : List Nat) (k : Nat) : Bool :=
  decide (r (ys.filter (fun y => y != k) ++ C) < r (ys ++ C))

def choose (pick : List Nat → Nat) (zs : List Nat) : Nat :=
  if pick zs ∈ zs then pick zs else zs.headD 0

/-- Winners of `(M / C) | xs` and the number of comparisons used.
A comparison of two distinct labels is three-way, so one split of
`zs` around a pivot costs `zs.length - 1`. -/
def solve (r : List Nat → Nat) (lt : Nat → Nat → Bool) (pick : List Nat → Nat) :
    Nat → List Nat → List Nat → List Nat × Nat
  | 0, _, _ => ([], 0)
  | fuel + 1, C, xs =>
    let ys := xs.filter (fun x => gain r C x)
    let co := ys.filter (fun x => isColoop r C ys x)
    let zs := ys.filter (fun x => !isColoop r C ys x)
    if zs.isEmpty then (co, 0) else
      let p := choose pick zs
      let lo := zs.filter (fun x => lt x p)
      let hi := zs.filter (fun x => lt p x)
      let a := solve r lt pick fuel C lo
      let b := solve r lt pick fuel (p :: (lo ++ C)) hi
      (co ++ (a.1 ++ ((if gain r (lo ++ C) p then [p] else []) ++ b.1)),
        (zs.length - 1) + a.2 + b.2)

def run (r : List Nat → Nat) (lt : Nat → Nat → Bool) (pick : List Nat → Nat)
    (E : List Nat) : List Nat × Nat :=
  solve r lt pick E.length [] E

variable {r : List Nat → Nat} {w : Nat → Nat}

theorem gain_congr (law : Lawful r) {A B : List Nat} (x : Nat)
    (h : ∀ y, y ∈ A ↔ y ∈ B) : gain r A x = gain r B x := by
  have h1 := law.ext A B h
  have h2 := law.ext (x :: A) (x :: B) (by intro y; simp [h y])
  simp [gain, h1, h2]

theorem loop_stays (law : Lawful r) {C A : List Nat} {l : Nat}
    (hl : gain r C l = false) (h : ∀ y, y ∈ C → y ∈ A) : r (l :: A) = r A := by
  have d := law.diminish l C A h
  have s := law.step l A
  simp [gain] at hl
  omega

theorem coloop_adds (law : Lawful r) {C ys A : List Nat} {k : Nat} (hk : k ∈ ys)
    (hc : isColoop r C ys k = true)
    (h : ∀ y, y ∈ A → y ∈ C ∨ (y ∈ ys ∧ y ≠ k)) : r (k :: A) = r A + 1 := by
  have e : r (k :: (ys.filter (fun y => y != k) ++ C)) = r (ys ++ C) :=
    law.ext _ _ (by
      intro y
      simp only [List.mem_cons, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
      constructor
      · rintro (rfl | ⟨h1, _⟩ | h1)
        · exact Or.inl hk
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (h1 | h1)
        · by_cases hy : y = k
          · exact Or.inl hy
          · exact Or.inr (Or.inl ⟨h1, hy⟩)
        · exact Or.inr (Or.inr h1))
  have d := law.diminish k A (ys.filter (fun y => y != k) ++ C) (by
    intro y hy
    simp only [List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
    rcases h y hy with h1 | ⟨h1, h2⟩
    · exact Or.inr h1
    · exact Or.inl ⟨h1, h2⟩)
  have s := law.step k A
  simp [isColoop] at hc
  omega

theorem strip_loops (law : Lawful r) {C A : List Nat} (x : Nat)
    (hCA : ∀ y, y ∈ C → y ∈ A) :
    ∀ S : List Nat, (∀ s, s ∈ S → gain r C s = false) →
      gain r (S ++ A) x = gain r A x := by
  intro S
  induction S with
  | nil => intro _; rfl
  | cons s S ih =>
    intro hS
    rw [← ih (fun t ht => hS t (List.mem_cons_of_mem _ ht))]
    have hs := hS s List.mem_cons_self
    have e1 : r (s :: (S ++ A)) = r (S ++ A) :=
      loop_stays law hs (fun y hy => List.mem_append_right _ (hCA y hy))
    have e2 : r (s :: x :: (S ++ A)) = r (x :: (S ++ A)) :=
      loop_stays law hs (fun y hy =>
        List.mem_cons_of_mem _ (List.mem_append_right _ (hCA y hy)))
    have e3 : r (x :: s :: (S ++ A)) = r (s :: x :: (S ++ A)) :=
      law.ext _ _ (by intro y; simp only [List.mem_cons]; exact or_left_comm)
    simp only [gain, List.cons_append, e1, e3, e2]

theorem strip_coloops (law : Lawful r) {C ys A : List Nat} (x : Nat) (hx : x ∈ ys) :
    ∀ S : List Nat, S.Nodup → x ∉ S →
      (∀ s, s ∈ S → s ∈ ys ∧ isColoop r C ys s = true) →
      (∀ y, y ∈ A → y ∈ C ∨ (y ∈ ys ∧ y ∉ S)) →
      gain r (S ++ A) x = gain r A x := by
  intro S
  induction S with
  | nil => intro _ _ _ _; rfl
  | cons s S ih =>
    intro nd hxS hS hA
    have nd' := List.nodup_cons.mp nd
    have hxs : x ≠ s := fun h => hxS (h ▸ List.mem_cons_self)
    rw [← ih nd'.2 (fun h => hxS (List.mem_cons_of_mem _ h))
      (fun t ht => hS t (List.mem_cons_of_mem _ ht))
      (fun y hy => (hA y hy).imp id
        (fun h => ⟨h.1, fun h' => h.2 (List.mem_cons_of_mem _ h')⟩))]
    have hs := hS s List.mem_cons_self
    have sub : ∀ y, y ∈ S ++ A → y ∈ C ∨ (y ∈ ys ∧ y ≠ s) := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact Or.inr ⟨(hS y (List.mem_cons_of_mem _ h)).1,
          fun e => nd'.1 (e ▸ h)⟩
      · exact (hA y h).imp id (fun h' => ⟨h'.1, fun e => h'.2 (e ▸ List.mem_cons_self)⟩)
    have e1 : r (s :: (S ++ A)) = r (S ++ A) + 1 := coloop_adds law hs.1 hs.2 sub
    have e2 : r (s :: x :: (S ++ A)) = r (x :: (S ++ A)) + 1 :=
      coloop_adds law hs.1 hs.2 (by
        intro y hy
        rcases List.mem_cons.mp hy with h | h
        · exact Or.inr ⟨h ▸ hx, h ▸ hxs⟩
        · exact sub y h)
    have e3 : r (x :: s :: (S ++ A)) = r (s :: x :: (S ++ A)) :=
      law.ext _ _ (by intro y; simp only [List.mem_cons]; exact or_left_comm)
    simp only [gain, List.cons_append, e1, e3, e2]
    simp

theorem mem_split (q : Nat → Bool) (C xs : List Nat) (x y : Nat) :
    y ∈ below w xs x ++ C ↔
      y ∈ (below w xs x).filter (fun s => !q s) ++ (below w (xs.filter q) x ++ C) := by
  simp only [below, List.mem_append, List.mem_filter, decide_eq_true_eq,
    Bool.not_eq_true']
  by_cases h : q y = true
  · simp [h]
  · simp [h]

/-- Deleting loops of `M / C` does not change who wins. -/
theorem wins_drop_loops (law : Lawful r) (C xs : List Nat) (x : Nat) :
    Wins r w C xs x ↔ Wins r w C (xs.filter (fun y => gain r C y)) x := by
  unfold Wins
  rw [gain_congr law x (mem_split (w := w) (fun y => gain r C y) C xs x)]
  rw [strip_loops law x (fun y hy => List.mem_append_right _ hy)]
  intro s hs
  have := (List.mem_filter.mp hs).2
  simpa using this

/-- Deleting coloops of `(M / C) | ys` does not change who wins among the rest. -/
theorem wins_drop_coloops (law : Lawful r) (C ys : List Nat) (nd : ys.Nodup) (x : Nat)
    (hx : x ∈ ys) (hxc : isColoop r C ys x = false) :
    Wins r w C ys x ↔ Wins r w C (ys.filter (fun y => !isColoop r C ys y)) x := by
  unfold Wins
  rw [gain_congr law x (mem_split (w := w) (fun y => !isColoop r C ys y) C ys x)]
  rw [strip_coloops law x hx]
  · exact (nd.filter _).filter _
  · intro h
    have := (List.mem_filter.mp h).2
    simp [hxc] at this
  · intro s hs
    have h1 := List.mem_filter.mp hs
    have h2 := List.mem_filter.mp h1.1
    exact ⟨h2.1, by simpa using h1.2⟩
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · have h1 := List.mem_filter.mp h
      have h2 := List.mem_filter.mp h1.1
      refine Or.inr ⟨h2.1, fun h' => ?_⟩
      have h3 := (List.mem_filter.mp h').2
      have h4 := h2.2
      simp at h3 h4
      simp [h3] at h4
    · exact Or.inl h

theorem loop_loses (law : Lawful r) (C xs : List Nat) (x : Nat)
    (hl : gain r C x = false) : ¬ Wins r w C xs x := by
  unfold Wins
  have := loop_stays law hl (A := below w xs x ++ C)
    (fun y hy => List.mem_append_right _ hy)
  simp [gain, this]

theorem coloop_wins (law : Lawful r) (C ys : List Nat) (x : Nat) (hx : x ∈ ys)
    (hc : isColoop r C ys x = true) : Wins r w C ys x := by
  unfold Wins
  have := coloop_adds law hx hc (A := below w ys x ++ C) (by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · have h1 := List.mem_filter.mp h
      refine Or.inr ⟨h1.1, fun e => ?_⟩
      have h2 := h1.2
      simp [e] at h2
    · exact Or.inl h)
  simp [gain, this]

theorem length_filter_lt (q : Nat → Bool) (p : Nat) :
    ∀ zs : List Nat, p ∈ zs → q p = false → (zs.filter q).length < zs.length := by
  intro zs
  induction zs with
  | nil => intro h; simp at h
  | cons z zs ih =>
    intro h hq
    have le := List.length_filter_le q zs
    by_cases hz : q z = true
    · have hne : p ≠ z := fun e => by simp [e, hz] at hq
      have := ih ((List.mem_cons.mp h).resolve_left hne) hq
      simp only [List.filter, hz, List.length_cons]
      omega
    · have hz' : q z = false := by simpa using hz
      simp only [List.filter, hz', List.length_cons]
      omega

theorem choose_mem (pick : List Nat → Nat) (zs : List Nat) (h : zs.isEmpty = false) :
    choose pick zs ∈ zs := by
  unfold choose
  split
  · assumption
  · cases zs with
    | nil => simp at h
    | cons z t => simp

theorem solve_correct (law : Lawful r) {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (pick : List Nat → Nat) :
    ∀ (fuel : Nat) (C xs : List Nat), xs.length ≤ fuel → xs.Nodup →
      (∀ a, a ∈ xs → ∀ b, b ∈ xs → w a = w b → a = b) →
      ∀ x, x ∈ (solve r lt pick fuel C xs).1 ↔ (x ∈ xs ∧ Wins r w C xs x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro C xs hl _ _ x
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [solve, this]
  | succ fuel ih =>
    intro C xs hl nd inj x
    -- names for the pieces of one step
    let ys := xs.filter (fun x => gain r C x)
    let zs := ys.filter (fun x => !isColoop r C ys x)
    have ndy : ys.Nodup := nd.filter _
    have ndz : zs.Nodup := ndy.filter _
    have ly : ys.length ≤ xs.length := List.length_filter_le _ _
    have lz : zs.length ≤ ys.length := List.length_filter_le _ _
    -- the three kinds of labels
    have key : (x ∈ xs ∧ Wins r w C xs x) ↔
        ((x ∈ ys ∧ isColoop r C ys x = true) ∨ (x ∈ zs ∧ Wins r w C zs x)) := by
      constructor
      · rintro ⟨hx, hw⟩
        by_cases hg : gain r C x = true
        · have hxy : x ∈ ys := List.mem_filter.mpr ⟨hx, hg⟩
          by_cases hc : isColoop r C ys x = true
          · exact Or.inl ⟨hxy, hc⟩
          · have hc' : isColoop r C ys x = false := by simpa using hc
            refine Or.inr ⟨List.mem_filter.mpr ⟨hxy, by simp [hc']⟩, ?_⟩
            exact (wins_drop_coloops law C ys ndy x hxy hc').mp
              ((wins_drop_loops law C xs x).mp hw)
        · exact absurd hw (loop_loses law C xs x (by simpa using hg))
      · rintro (⟨hxy, hc⟩ | ⟨hxz, hw⟩)
        · exact ⟨(List.mem_filter.mp hxy).1,
            (wins_drop_loops law C xs x).mpr (coloop_wins law C ys x hxy hc)⟩
        · have h1 := List.mem_filter.mp hxz
          have hc' : isColoop r C ys x = false := by simpa using h1.2
          exact ⟨(List.mem_filter.mp h1.1).1,
            (wins_drop_loops law C xs x).mpr
              ((wins_drop_coloops law C ys ndy x h1.1 hc').mpr hw)⟩
    rw [key]
    unfold solve
    simp only []
    by_cases he : zs.isEmpty = true
    · have hz : zs = [] := List.isEmpty_iff.mp he
      have he' : (List.filter (fun x => !isColoop r C (List.filter (fun x => gain r C x) xs) x)
          (List.filter (fun x => gain r C x) xs)).isEmpty = true := he
      simp only [he', ite_true]
      show x ∈ ys.filter (fun x => isColoop r C ys x) ↔ _
      rw [hz]
      simp [List.mem_filter]
    · have he' : ¬ (List.filter (fun x => !isColoop r C (List.filter (fun x => gain r C x) xs) x)
          (List.filter (fun x => gain r C x) xs)).isEmpty = true := he
      simp only [he']
      have hp : choose pick zs ∈ zs := choose_mem pick zs (by simpa using he)
      generalize hpd : choose pick zs = p at hp
      let lo := zs.filter (fun x => lt x p)
      let hi := zs.filter (fun x => lt p x)
      have injz : ∀ a, a ∈ zs → ∀ b, b ∈ zs → w a = w b → a = b := fun a ha b hb =>
        inj a (List.mem_filter.mp (List.mem_filter.mp ha).1).1
          b (List.mem_filter.mp (List.mem_filter.mp hb).1).1
      have llo : lo.length ≤ fuel := by
        have := length_filter_lt (fun x => lt x p) p zs hp (by simp [ord])
        show (zs.filter (fun x => lt x p)).length ≤ fuel
        omega
      have lhi : hi.length ≤ fuel := by
        have := length_filter_lt (fun x => lt p x) p zs hp (by simp [ord])
        show (zs.filter (fun x => lt p x)).length ≤ fuel
        omega
      have ha := ih C lo llo (ndz.filter _)
        (fun a ha b hb => injz a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1) x
      have hb := ih (p :: (lo ++ C)) hi lhi (ndz.filter _)
        (fun a ha b hb => injz a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1) x
      -- membership of the cells
      have mlo : ∀ y, y ∈ lo ↔ (y ∈ zs ∧ w y < w p) := by
        intro y; simp [lo, List.mem_filter, ord]
      have mhi : ∀ y, y ∈ hi ↔ (y ∈ zs ∧ w p < w y) := by
        intro y; simp [hi, List.mem_filter, ord]
      -- the three cases of the split
      have wlo : x ∈ lo → (Wins r w C zs x ↔ Wins r w C lo x) := by
        intro hx
        have hxp := ((mlo x).mp hx).2
        unfold Wins
        rw [gain_congr law x]
        intro y
        simp only [below, List.mem_append, List.mem_filter, decide_eq_true_eq, mlo]
        constructor
        · rintro (⟨h1, h2⟩ | h1)
          · exact Or.inl ⟨⟨h1, by omega⟩, h2⟩
          · exact Or.inr h1
        · rintro (⟨⟨h1, _⟩, h2⟩ | h1)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h1
      have wp : Wins r w C zs p ↔ gain r (lo ++ C) p = true := by
        unfold Wins
        rw [gain_congr law p]
        intro y
        simp only [below, List.mem_append, List.mem_filter, decide_eq_true_eq, mlo]
      have whi : x ∈ hi → (Wins r w C zs x ↔ Wins r w (p :: (lo ++ C)) hi x) := by
        intro hx
        have hxp := ((mhi x).mp hx).2
        unfold Wins
        rw [gain_congr law x]
        intro y
        simp only [below, List.mem_append, List.mem_filter, decide_eq_true_eq,
          List.mem_cons, mlo, mhi]
        constructor
        · rintro (⟨h1, h2⟩ | h1)
          · by_cases e : w y = w p
            · exact Or.inr (Or.inl (injz y h1 p hp e))
            · by_cases l : w y < w p
              · exact Or.inr (Or.inr (Or.inl ⟨h1, l⟩))
              · exact Or.inl ⟨⟨h1, by omega⟩, h2⟩
          · exact Or.inr (Or.inr (Or.inr h1))
        · rintro (⟨⟨h1, _⟩, h2⟩ | rfl | ⟨h1, h2⟩ | h1)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inl ⟨hp, hxp⟩
          · exact Or.inl ⟨h1, by omega⟩
          · exact Or.inr h1
      -- every label of zs is in exactly one cell
      have tri : x ∈ zs → (x ∈ lo ∨ x = p ∨ x ∈ hi) := by
        intro hx
        by_cases e : w x = w p
        · exact Or.inr (Or.inl (injz x hx p hp e))
        · by_cases l : w x < w p
          · exact Or.inl ((mlo x).mpr ⟨hx, l⟩)
          · exact Or.inr (Or.inr ((mhi x).mpr ⟨hx, by omega⟩))
      have plo : p ∉ lo := fun h => by have := ((mlo p).mp h).2; omega
      have phi : p ∉ hi := fun h => by have := ((mhi p).mp h).2; omega
      have dis : x ∈ lo → x ∉ hi := fun h h' => by
        have := ((mlo x).mp h).2
        have := ((mhi x).mp h').2
        omega
      show x ∈ ys.filter (fun x => isColoop r C ys x) ++
          ((solve r lt pick fuel C lo).1 ++
            ((if gain r (lo ++ C) p = true then [p] else []) ++
              (solve r lt pick fuel (p :: (lo ++ C)) hi).1)) ↔ _
      simp only [List.mem_append, List.mem_filter, ha, hb]
      have mid : x ∈ (if gain r (lo ++ C) p = true then [p] else []) ↔
          (x = p ∧ gain r (lo ++ C) p = true) := by
        split <;> simp_all
      rw [mid]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨((mlo x).mp h1).1, (wlo h1).mpr h2⟩
        · exact Or.inr ⟨hp, wp.mpr h2⟩
        · exact Or.inr ⟨((mhi x).mp h1).1, (whi h1).mpr h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · rcases tri h1 with h | h | h
          · exact Or.inr (Or.inl ⟨h, (wlo h).mp h2⟩)
          · subst h; exact Or.inr (Or.inr (Or.inl ⟨rfl, wp.mp h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h, (whi h).mp h2⟩))

/-- The solver returns exactly the greedy optimum, for every pivot rule. -/
theorem run_correct (law : Lawful r) {lt : Nat → Nat → Bool}
    (ord : ∀ x y, lt x y = decide (w x < w y)) (pick : List Nat → Nat)
    (E : List Nat) (nd : E.Nodup)
    (inj : ∀ a, a ∈ E → ∀ b, b ∈ E → w a = w b → a = b) (x : Nat) :
    x ∈ (run r lt pick E).1 ↔ (x ∈ E ∧ Wins r w [] E x) :=
  solve_correct law ord pick E.length [] E (Nat.le_refl _) nd inj x

end LinearMatroid.Runnable
