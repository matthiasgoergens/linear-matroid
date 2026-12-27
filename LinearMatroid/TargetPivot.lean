import LinearMatroid.ParallelScores
import LinearMatroid.SlotColumns

/-! Pivots local to a target. Each reference basis is represented by
an order that puts its elements first. No relation to true prices is needed. -/
namespace LinearMatroid.TargetPivot
open InversionMatch ParallelScores DotCells Freeze HiddenHierarchy SlotColumns
variable {α : Type}
def drop (D : Mask α) (j : α) : Mask α := fun i => D i ∧ i ≠ j

variable (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
include xs full

omit xs full in
theorem outside (q : Order α) (b y : α) (h : fund M q y b) :
    ¬ Closed M (drop (win M q) b) y := Nat.ne_of_gt h.2

theorem cheapest (p q : Order α) (b y : α) (h : fund M q y b)
    (low : ∀ z, fund M q z b → p.pos y ≤ p.pos z) : win M p y := by
  apply Classical.byContradiction
  intro no
  apply outside M q b y h
  apply through M xs full (D := before p y)
  · intro z hz
    have bad : ¬ fund M q z b := fun e => Nat.not_le_of_lt hz (low z e)
    have := M.step z (drop (win M q) b)
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => bad ⟨h.1,l⟩)) this.1
  exact Nat.le_antisymm (Nat.le_of_not_gt no) (M.step _ _).1

theorem dearest (p q : Order α) (y j : α) (h : fund M q y j)
    (low : p.pos y < p.pos j)
    (high : ∀ i, fund M q y i → p.pos i ≤ p.pos j) : ¬win M p j := by
  let S := drop (fund M q y) j
  have sub : Sub S (drop (win M q) j) := fun _ a => ⟨a.1.1,a.2⟩
  have inc : M.r S < M.r (add y S) := Rank.smaller sub h.2
  have eq : add j S = fund M q y := by funext i; simp only [S,drop,add]; grind
  have span : M.r (add y (fund M q y)) ≤ M.r (fund M q y) := (canonical xs full M q).span y
  rw [← eq,show add y (add j S) = add j (add y S) by funext i; simp [add,or_left_comm]] at span
  have := M.step j S
  have beforeJ : Sub (add y S) (before p j) := by
    intro i hi
    rcases hi with rfl|a
    · exact low
    exact Nat.lt_of_le_of_ne (high i a.1) (fun e => a.2 (p.inj e))
  intro w
  have l := Rank.smaller beforeJ w
  omega

omit xs full in
theorem fullRank (q : Order α) : M.r (win M q) = M.r (fun _ => True) := by
  have a := prefRank M q q.size
  rw [show DotCells.pre q q.size (win M q) = win M q by funext z; simp [DotCells.pre,q.bound]] at a
  simpa [q.bound] using a

omit xs full in
theorem closedMem {D : Mask α} {x : α} (h : D x) : Closed M D x := by
  unfold Closed
  rw [show add x D = D by funext i; simp only [add]; grind]

/-- A surviving exchange cannot jump between the two sides of a
cut in the initial graph of expensive rows and cheap columns. -/
theorem localStep (q t : Order α) (R C : Mask α) (b y j : α)
    (target : R b)
    (outsideC : ¬ C y → Sub (fund M q y) (fun i => win M q i ∧ ¬ R i))
    (outsideR : ¬ R j → ∀ z, C z → ¬ fund M q z j)
    (fixed : ∀ i, win M q i → ¬ R i → win M t i)
    (allowed : ∀ i, win M t i → win M q i ∨ C i)
    (oldRow : win M q j)
    (e : fund M t y b) (f : fund M t y j) : C y ∧ R j := by
  have cy : C y := by
    apply Classical.byContradiction
    intro no
    have sub : Sub (fund M q y) (drop (win M t) b) := by
      intro i h
      obtain ⟨a,d⟩ := outsideC no i h
      exact ⟨fixed i a d,fun eq => d (eq ▸ target)⟩
    exact Nat.not_lt_of_ge ((canonical xs full M q).span y) (Rank.smaller sub e.2)
  refine ⟨cy,?_⟩
  apply Classical.byContradiction
  intro no
  let H := drop (win M q) j
  let D := drop (win M t) j
  have c (z : α) (hz : C z) : Closed M H z :=
    Nat.le_antisymm (Nat.le_of_not_gt (fun a => outsideR no z hz ⟨oldRow,a⟩)) (M.step _ _).1
  have sp : Spans M H (add y D) := by
    intro z hz
    rcases hz with rfl|a
    · exact c _ cy
    rcases allowed z a.1 with h|h
    · exact closedMem M ⟨h,a.2⟩
    exact c z h
  have a := absorb M xs full sp
  have u := mono M xs full (A := add y D) (B := join H (add y D)) (fun _ h => .inr h)
  have v := mono M xs full (A := win M t) (B := add j D) (by
    intro i hi; by_cases h : i = j
    · exact .inl h
    exact .inr ⟨hi,h⟩)
  have low : M.r D < M.r (add y D) := f.2
  have high : M.r H < M.r (add j H) := by
    have bb : fund M q j j := by
      apply Classical.byContradiction
      intro bad
      have sub : Sub (fund M q j) (before q j) := fun i hi =>
        Nat.lt_of_le_of_ne ((canonical xs full M q).early j i hi)
          (fun eq => bad (q.inj eq ▸ hi))
      exact Nat.not_lt_of_ge ((canonical xs full M q).span j) (Rank.smaller sub oldRow)
    exact bb.2
  have := M.step j D
  have := mono M xs full (A := add j H) (B := fun _ => True) (fun _ _ => trivial)
  rw [fullRank M t] at v
  omega

/-- A trace can stop early. The last move is allowed to eject b.
The proof of the bill needs no extremality of either selected endpoint. -/
inductive Trace (p : Order α) (b : α) : Order α → Order α → Nat → Prop
  | nil (q : Order α) : Trace p b q q 0
  | step {q t u : Order α} {n : Nat} {y j : α}
      (prev : Trace p b q t n)
      (cheap : p.pos y < p.pos b) (dear : p.pos b ≤ p.pos j)
      (e : fund M t y b) (f : fund M t y j)
      (swap : win M u = add y (drop (win M t) j)) : Trace p b q u (n+1)

def keep (M : Rank α) (q : Order α) (R : Mask α) : Mask α :=
  fun i => win M q i ∧ ¬R i

theorem account (p q u : Order α) (b : α) (R C : Mask α)
    (target : R b)
    (cheapC : ∀ y, C y → p.pos y < p.pos b)
    (closed : ∀ y j, p.pos y < p.pos b → p.pos b ≤ p.pos j →
      fund M q y j → (R j ↔ C y))
    (dearR : ∀ j, R j → p.pos b ≤ p.pos j)
    (n : Nat) (h : Trace M p b q u n) :
    ∃ X : Mask α, Sub X C ∧
      Sub (join (keep M q R) X) (win M u) ∧
      (∀ i, win M u i → win M q i ∨ C i) ∧
      M.r (join (keep M q R) X) = M.r (keep M q R) + n := by
  induction h with
  | nil =>
    refine ⟨fun _ => False,fun _ a => a.elim,?_,fun _ h => .inl h,?_⟩
    · exact fun _ a => (a.resolve_right id).1
    rw [show join (keep M q R) (fun _ => False) = keep M q R by funext i; simp [join],Nat.add_zero]
  | @step t u n y j prev cheap dear e f swap ih =>
    obtain ⟨X,sub,inside,allowed,eq⟩ := ih
    have old := (allowed j f.1).resolve_right (fun a => Nat.not_lt_of_ge dear (cheapC j a))
    have curr : C y ∧ R j := by
      refine localStep M xs full q t R C b y j target ?_ ?_
        (fun i a l => inside i (.inl ⟨a,l⟩)) allowed old e f
      · intro no i a
        exact ⟨a.1,fun k => no ((closed y i cheap (dearR i k) a).mp k)⟩
      intro no z a g
      exact no ((closed z j (cheapC z a) dear g).mpr a)
    let A := join (keep M q R) X
    have stay : Sub A (drop (win M t) j) := by
      intro i a
      refine ⟨inside i a,?_⟩
      intro h
      subst i
      exact a.elim (fun v => v.2 curr.2) (fun v => Nat.not_lt_of_ge dear (cheapC j (sub j v)))
    have inc : M.r A < M.r (add y A) := Rank.smaller stay f.2
    refine ⟨add y X,?_,?_,?_,?_⟩
    · intro i a
      rcases a with rfl|a
      · exact curr.1
      exact sub i a
    · rw [swap]
      intro i a
      rcases a with a|h|a
      · exact .inr (stay i (.inl a))
      · exact .inl h
      exact .inr (stay i (.inr a))
    · rw [swap]
      intro i a
      rcases a with rfl|a
      · exact .inr curr.1
      exact allowed i a.1
    rw [show join (keep M q R) (add y X) = add y A by
      funext i; simp only [join,add,A]; grind]
    change M.r A = _ at eq
    have := M.step y A
    omega

theorem budget (p q u : Order α) (b : α) (R C : Mask α)
    (target : R b)
    (cheapC : ∀ y, C y → p.pos y < p.pos b)
    (closed : ∀ y j, p.pos y < p.pos b → p.pos b ≤ p.pos j →
      fund M q y j → (R j ↔ C y))
    (dearR : ∀ j, R j → p.pos b ≤ p.pos j)
    (n : Nat) (h : Trace M p b q u n) :
    M.r (keep M q R) + n ≤ M.r (join (keep M q R) C) := by
  obtain ⟨X,s,_,_,a⟩ := account M xs full p q u b R C target cheapC closed dearR n h
  rw [← a]
  exact mono M xs full (fun i h => h.imp_right (s i))

end LinearMatroid.TargetPivot
