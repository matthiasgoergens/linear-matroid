import LinearMatroid.DisagreementClock

/-! Pool adaptive tests with integer tickets. An oracle is called only
when a comparison is fully funded. A different small union of probes can
witness detection of each rival. -/
namespace LinearMatroid.ProbeTickets
variable {α : Type} [DecidableEq α]

inductive Test (α : Type) where
  | done
  | ask (x : α) (no yes : Test α)

structure State (α : Type) where
  credit : List α
  answers : List (α × Bool)

def start : State α := ⟨[],[]⟩

def next (s : State α) : Test α → Option α
  | .done => none
  | .ask x no yes =>
    match s.answers.lookup x with
    | none => some x
    | some false => next s no
    | some true => next s yes

def pay (p : α → Bool) (b : Nat) (s : State α) (x : α) : State α :=
  let l := x :: s.credit
  if l.count x = b then ⟨l,(x,p x)::s.answers⟩ else ⟨l,s.answers⟩

def tick (p : α → Bool) (b : Nat) (s : State α) (t : Test α) : State α :=
  match next s t with
  | none => s
  | some x => pay p b s x

def run (p : α → Bool) (b : Nat) (s : State α) (ts : List (Test α)) :=
  ts.foldl (tick p b) s

/-- All answers in this state agree with the indicated oracle. -/
def fits (p : α → Bool) (s : State α) : Prop :=
  ∀ e ∈ s.answers, p e.1 = e.2

def sound (p : α → Bool) (b : Nat) (s : State α) : Prop :=
  fits p s ∧ (s.answers.map Prod.fst).Nodup ∧
  ∀ x, s.credit.count x ≤ b ∧
    (s.answers.lookup x = none ↔ s.credit.count x < b)

variable {p q : α → Bool} {b : Nat} {s : State α}

theorem fresh (t : Test α) (x : α) (e : next s t = some x) :
    s.answers.lookup x = none := by
  induction t with
  | done => simp [next] at e
  | ask y no yes l r =>
    unfold next at e
    split at e
    · simp at e; subst y; assumption
    · exact l e
    · exact r e

theorem fund (h : sound p b s) (x : α) (u : s.answers.lookup x = none) :
    sound p b (pay p b s x) := by
  obtain ⟨f,c,a⟩ := h
  have small := (a x).2.mp u
  have eq : (x :: s.credit).count x = s.credit.count x + 1 := by simp
  unfold pay
  dsimp only
  split
  · refine ⟨?_,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl|m
      · rfl
      · exact f e m
    · apply List.nodup_cons.mpr
      refine ⟨?_,c⟩
      intro mem
      obtain ⟨e,m,ex⟩ := List.mem_map.mp mem
      have := List.lookup_eq_none_iff.mp u e m
      simp [ex] at this
    · intro y
      by_cases yx : y = x
      · subst y; simp; omega
      · simpa [yx,Ne.symm yx] using a y
  · refine ⟨f,c,?_⟩
    intro y
    by_cases yx : y = x
    · subst y; simp [u]; omega
    · simpa [yx,Ne.symm yx] using a y

theorem lower (l coins : List α) (nd : l.Nodup)
    (funded : ∀ x ∈ l, b ≤ coins.count x) : b*l.length ≤ coins.length := by
  induction l generalizing coins with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp nd
    let rest := coins.filter fun y => !(y == x)
    have h := ih rest d (by
      intro y hy
      have yx : y ≠ x := fun e => a (e ▸ hy)
      unfold rest
      rw [List.count_filter (by simp [yx])]
      exact funded y (by simp [hy]))
    have c := funded x (by simp)
    have len : coins.count x + rest.length = coins.length := by
      rw [List.count_eq_length_filter]
      simpa [rest] using (List.filter_append_perm (fun y => y == x) coins).length_eq
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem execute (ts : List (Test α)) (h : sound p b s) :
    sound p b (run p b s ts) ∧ (run p b s ts).credit.length ≤ s.credit.length + ts.length := by
  induction ts generalizing s with
  | nil => simpa [run] using h
  | cons t ts ih =>
    have one : sound p b (tick p b s t) ∧ (tick p b s t).credit.length ≤ s.credit.length + 1 := by
      unfold tick
      split
      · exact ⟨h, by omega⟩
      · refine ⟨fund h _ (fresh t _ (by assumption)),?_⟩
        unfold pay
        dsimp only
        split <;> simp
    obtain ⟨a,c⟩ := ih one.1
    exact ⟨a, Nat.le_trans c (by rw [List.length_cons]; omega)⟩

theorem initial (p : α → Bool) (pos : 0 < b) : sound p b start := by
  simp [sound,fits,start,pos]

theorem cost (p : α → Bool) (ts : List (Test α)) (pos : 0 < b) :
    b * (run p b start ts).answers.length ≤ ts.length := by
  obtain ⟨h,c⟩ := execute ts (initial p pos)
  have l := lower _ (run p b start ts).credit h.2.1 (b := b) (by
    intro x hx
    apply Nat.le_of_not_gt
    intro lt
    have a := List.lookup_eq_none_iff.mp ((h.2.2 x).2.mpr lt)
    obtain ⟨e,m,ex⟩ := List.mem_map.mp hx
    specialize a e m
    simp [ex] at a)
  rw [List.length_map] at l
  exact Nat.le_trans l (by simpa [start] using c)

/-- The path through the first different reply is contained in B. -/
def detects (p q : α → Bool) (B : List α) : Test α → Bool
  | .done => false
  | .ask x no yes => B.contains x &&
    (p x != q x || if p x then detects p q B yes else detects p q B no)

theorem agreed (h : fits p s) (x : α) (v : Bool) (e : s.answers.lookup x = some v) :
    p x = v := by
  obtain ⟨l,r,a,_⟩ := List.lookup_eq_some_iff.mp e
  exact h (x,v) (by simp [a])

theorem forced (hp : fits p s) (hq : fits q s) (B : List α) (t : Test α)
    (d : detects p q B t) : ∃ x ∈ B, next s t = some x := by
  induction t with
  | done => simp [detects] at d
  | ask x no yes l r =>
    unfold next
    split
    · exact ⟨x,by simpa using (Bool.and_eq_true _ _ |>.mp d).1,rfl⟩
    · rename_i e
      apply l
      simpa [detects,agreed hp x _ e,agreed hq x _ e] using (Bool.and_eq_true _ _ |>.mp d).2
    · rename_i e
      apply r
      simpa [detects,agreed hp x _ e,agreed hq x _ e] using (Bool.and_eq_true _ _ |>.mp d).2

def here (B : List α) (s : State α) := (s.credit.filter B.contains).length

theorem prior (t : Test α) (h : fits q (tick p b s t)) : fits q s := by
  intro e m
  apply h
  unfold tick
  split
  · exact m
  · unfold pay
    dsimp only
    split <;> simp [m]

theorem debit (B : List α) (t : Test α) (hp : fits p s) (hq : fits q s) :
    here B s + (if detects p q B t then 1 else 0) ≤ here B (tick p b s t) := by
  by_cases d : detects p q B t = true
  · obtain ⟨x,m,a⟩ := forced hp hq B t d
    simp only [tick,a,here,pay,d,ite_true]
    split <;> simp [m]
  · simp [d,tick]
    split
    · exact Nat.le_refl _
    · unfold pay here
      dsimp only
      split <;> simp [List.filter_cons] <;> split <;> simp

theorem trace (ts : List (Test α)) (B : List α) (hp : sound p b s)
    (hq : fits q (run p b s ts)) :
    fits q s ∧ here B s + (ts.filter (detects p q B)).length ≤ here B (run p b s ts) := by
  induction ts generalizing s with
  | nil => exact ⟨hq,by simp [run]⟩
  | cons t ts ih =>
    have a : sound p b (tick p b s t) := (execute [t] hp).1
    obtain ⟨f,r⟩ := ih a hq
    have g := prior t f
    have u := debit (b := b) B t hp.1 g
    refine ⟨g,Nat.le_trans ?_ r⟩
    simp only [List.filter_cons]
    split <;> simp_all only [List.length_cons,ite_true,ite_false,Bool.false_eq_true] <;> omega

/-- For every surviving rival and every set of queries B, the tests
separating the two orders inside B consume at most b tickets per query. -/
theorem hall (ts : List (Test α)) (B : List α) (pos : 0 < b)
    (hq : fits q (run p b start ts)) :
    (ts.filter (detects p q B)).length ≤ b * B.length := by
  have h := initial p pos
  have s := (execute ts h).1
  have t := (trace ts B h hq).2
  apply Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) t)
  apply DisagreementClock.shared B _ b
  · intro x hx
    simpa using (List.mem_filter.mp hx).2
  · intro x _
    exact Nat.le_trans (List.Sublist.count_le x List.filter_sublist) (s.2.2 x).1

/-- A uniform family of local tests gives a bounded comparison predictor.
far can be any predicate on possible answers, e.g. large greedy distance. -/
theorem recover (ts : List (Test α)) (pos : 0 < b) (far : (α → Bool) → Prop)
    (sep : ∀ q, far q → ∃ B : List α, b * B.length < (ts.filter (detects p q B)).length) :
    b * (run p b start ts).answers.length ≤ ts.length ∧
    ∀ q, fits q (run p b start ts) → ¬far q := by
  refine ⟨cost p ts pos,?_⟩
  intro q f bad
  obtain ⟨B,a⟩ := sep q bad
  exact Nat.not_lt_of_ge (hall ts B pos f) a

open InversionMatch ExchangeCover
variable {V : Type} [DecidableEq V]

def oracle (o : Order V) (e : V × V) := decide (o.pos e.1 < o.pos e.2)

/-- A family of tests touches the requested pairs on the realised path.
An earlier disagreement also counts as detection in a rival order. -/
def touches (p : α → Bool) (B J : List α) : Test α → Bool
  | .done => false
  | .ask x no yes => B.contains x &&
    (J.contains x || if p x then touches p B J yes else touches p B J no)

theorem separates (B J : List α) (rev : ∀ x ∈ J, p x ≠ q x)
    (t : Test α) (a : touches p B J t) : detects p q B t := by
  induction t with
  | done => simp [touches] at a
  | ask x no yes l r =>
    simp only [touches,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at a
    simp only [detects,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem]
    refine ⟨a.1,?_⟩
    rcases a.2 with m|h
    · exact .inl (by simp [rev x m])
    · right
      split at h <;> simp_all

/-- A purely one-order hypothesis. Every large matching across the
actual optimum can use its own set B and its own subfamily of tests.
The missed labels are counted on the rival side. -/
theorem basisBound (M : Rank V) (o : Order V) (R : V → V → Prop) (ho : respects R o)
    (ts : List (Test (V × V))) (pos : 0 < b) (k : Nat)
    (cover : ∀ J : List (V × V), (J.map Prod.fst).Nodup → (J.map Prod.snd).Nodup →
      (∀ e ∈ J, win M o e.1 ∧ ¬win M o e.2 ∧ SwapComponents.edge M R e.1 e.2 ∧
        o.pos e.1 < o.pos e.2) → k < J.length →
      ∃ B, b * B.length < (ts.filter (touches (oracle o) B J)).length)
    (r : Order V) (hr : respects R r) (agree : fits (oracle r) (run (oracle o) b start ts))
    (xs : List V) (nd : xs.Nodup) (bad : ∀ y ∈ xs, win M r y ∧ ¬win M o y) :
    xs.length ≤ k := by
  obtain ⟨J,eq,d,g⟩ := matching ho hr xs nd bad
  apply Nat.le_of_not_gt
  intro a
  have h : k < J.length := by simpa only [← eq,List.length_map] using a
  obtain ⟨B,f⟩ := cover J d (eq.symm ▸ nd) (by
    intro e he
    obtain ⟨w,n,u,l,_⟩ := (g e he).2
    exact ⟨w,n,u,l⟩) h
  have rev : ∀ e ∈ J, oracle o e ≠ oracle r e := by
    intro e he
    obtain ⟨_,_,_,l,m⟩ := (g e he).2
    simp [oracle,l,Nat.not_lt_of_ge (Nat.le_of_lt m)]
  have sub : (ts.filter (touches (oracle o) B J)).Sublist
      (ts.filter (detects (oracle o) (oracle r) B)) :=
    by
      have eq : (ts.filter (detects (oracle o) (oracle r) B)).filter (touches (oracle o) B J) =
          ts.filter (touches (oracle o) B J) := by
        rw [List.filter_filter]
        congr 1
        funext t
        by_cases a : touches (oracle o) B J t = true
        · simp [a,separates B J rev t a]
        · simp [a]
      exact eq ▸ List.filter_sublist
  exact Nat.not_lt_of_ge (Nat.le_trans sub.length_le (hall ts B pos agree)) f

end LinearMatroid.ProbeTickets
