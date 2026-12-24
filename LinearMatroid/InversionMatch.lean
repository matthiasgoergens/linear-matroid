import LinearMatroid.Cover

/-! Match greedy disagreements by pairs reversed between the two orders. -/
namespace LinearMatroid.InversionMatch
variable {α : Type}

structure Order (α : Type) where
  pos : α → Nat
  inj : ∀ {x y}, pos x = pos y → x = y
  size : Nat
  bound : ∀ x, pos x < size

def win (M : Rank α) (p : Order α) (x : α) :=
  let A := fun z => p.pos z < p.pos x
  M.r A < M.r (add x A)

def rect (p q : Order α) (x : α) (j : Nat) : Mask α :=
  fun z => p.pos z < p.pos x ∨ q.pos z < j

def live (M : Rank α) (p q : Order α) (x : α) (j : Nat) :=
  M.r (rect p q x j) < M.r (add x (rect p q x j))

def dot (M : Rank α) (p q : Order α) (x y : α) :=
  live M p q x (q.pos y) ∧ ¬live M p q x (q.pos y + 1)

variable {M : Rank α} {p q : Order α} {x y z : α}

theorem earlier {i j : Nat} (h : i ≤ j) (e : live M p q x j) : live M p q x i :=
  Rank.smaller (fun _ a => a.imp_right (fun b => Nat.lt_of_lt_of_le b h)) e

theorem source (d : dot M p q x y) : win M p x :=
  Rank.smaller (fun _ h => Or.inl h) d.1

theorem unique (a : dot M p q x y) (b : dot M p q x z) : y = z := by
  apply q.inj
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => b.2 (earlier h a.1))
    (Nat.le_of_not_gt fun h => a.2 (earlier h b.1))

theorem nextRect (p q : Order α) (x y : α) :
    rect p q x (q.pos y + 1) = add y (rect p q x (q.pos y)) := by
  funext a
  have eq : a = y ↔ q.pos a = q.pos y := ⟨fun h => h ▸ rfl, fun h => q.inj h⟩
  simp only [rect,add,eq]
  apply propext
  omega

theorem transpose (a : dot M p q x y) : dot M q p y x := by
  let A := rect p q x (q.pos y)
  have eq : rect q p y (p.pos x) = A := by funext t; exact propext or_comm
  have comm : add y (add x A) = add x (add y A) := by funext t; simp [add,or_left_comm]
  unfold dot live at *
  rw [nextRect] at a
  rw [nextRect,eq,comm]
  change M.r A < M.r (add x A) ∧ ¬ M.r (add y A) < M.r (add x (add y A)) at a
  have := M.step y (add x A)
  rw [comm] at this
  have := M.step y A
  omega

theorem direction (a : dot M p q x y) (ne : x ≠ y) : q.pos y < q.pos x := by
  have b := a.1
  apply Classical.byContradiction
  intro h
  have lt : q.pos x < q.pos y :=
    Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e => ne (q.inj e))
  have eq : add x (rect p q x (q.pos y)) = rect p q x (q.pos y) := by
    funext t
    exact propext ⟨fun e => e.elim (fun f => Or.inr (f.symm ▸ lt)) id, Or.inr⟩
  unfold live at b
  rw [eq] at b
  omega

theorem existsDot (w : win M p x) (q : Order α) : ∃ y, dot M p q x y := by
  have start : live M p q x 0 := by
    have eq : rect p q x 0 = fun z => p.pos z < p.pos x := by funext t; simp [rect]
    unfold live
    rw [eq]
    exact w
  have stop : ¬ live M p q x q.size := by
    have eq : add x (rect p q x q.size) = rect p q x q.size := by
      funext t
      exact propext ⟨fun _ => Or.inr (q.bound t), Or.inr⟩
    simp [live,eq]
  suffices ∀ j, ¬ live M p q x j → ∃ y, dot M p q x y from this _ stop
  intro j
  induction j with
  | zero => exact fun h => False.elim (h start)
  | succ j ih =>
    intro h
    by_cases l : live M p q x j
    · by_cases e : ∃ y, q.pos y = j
      · obtain ⟨y,rfl⟩ := e
        exact ⟨y,l,h⟩
      · have eq : rect p q x (j+1) = rect p q x j := by
          funext t
          have ne : q.pos t ≠ j := fun g => e ⟨t,g⟩
          unfold rect
          apply propext
          omega
        unfold live at h
        rw [eq] at h
        exact False.elim (h l)
    · exact ih l

inductive Path (M : Rank α) (p q : Order α) : α → α → Prop
  | done (x : α) : Path M p q x x
  | step {x y z : α} : dot M p q x y → x ≠ y → Path M p q y z → Path M p q x z

theorem append (h : Path M p q x y) (d : dot M p q y z) (ne : y ≠ z) :
    Path M p q x z := by
  induction h with
  | done => exact .step d ne (.done _)
  | step a b _ ih => exact .step a b (ih d ne)

theorem backwards (h : Path M p q x y) : Path M q p y x := by
  induction h with
  | done => exact .done _
  | step a b _ ih => exact append ih (transpose a) (Ne.symm b)

theorem endpoint (h : Path M p q x y) (k : Path M p q x z)
    (a : ¬win M p y) (b : ¬win M p z) : y = z := by
  induction h with
  | done =>
    cases k with
    | done => rfl
    | step d _ _ => exact False.elim (a (source d))
  | step d _ _ ih =>
    cases k with
    | done => exact False.elim (b (source d))
    | step e _ t =>
      cases unique d e
      exact ih t a

theorem descend (h : Path M p q x y) : q.pos y ≤ q.pos x := by
  induction h with
  | done => exact Nat.le_refl _
  | step d ne _ ih => exact Nat.le_trans ih (Nat.le_of_lt (direction d ne))

theorem finish (fuel : Nat) (lt : q.pos x < fuel)
    (no : ¬dot M p q x x) : ∃ y, Path M p q x y ∧ ¬win M p y := by
  induction fuel generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases w : win M p x
    · obtain ⟨z,d⟩ := existsDot w q
      have ne : x ≠ z := fun h => no (h ▸ d)
      have := direction d ne
      obtain ⟨y,t,e⟩ := ih (x := z) (by omega) (fun f =>
        ne (unique (transpose d) (transpose f)))
      exact ⟨y,.step d ne t,e⟩
    · exact ⟨x,.done _,w⟩

def paired (M : Rank α) (p q : Order α) (x y : α) :=
  (win M p x ∧ ¬win M q x) ∧ (win M q y ∧ ¬win M p y) ∧ Path M p q x y

theorem reversePair (h : paired M p q x y) : paired M q p y x :=
  ⟨h.2.1,h.1,backwards h.2.2⟩

theorem matching (w : win M p x) (l : ¬win M q x) :
    ∃ y, paired M p q x y ∧ ∀ z, paired M p q x z → y = z := by
  obtain ⟨y,t,e⟩ := finish (p := p) (M := M) q.size (q.bound x)
    (fun d => l (source (transpose d)))
  have wy : win M q y := by
    cases backwards t with
    | done => exact False.elim (e w)
    | step d _ _ => exact source d
  exact ⟨y,⟨⟨w,l⟩,⟨wy,e⟩,t⟩,fun _ h => endpoint t h.2.2 e h.2.1.2⟩

theorem inversion (h : paired M p q x y) : p.pos x < p.pos y ∧ q.pos y < q.pos x := by
  have ne : x ≠ y := fun e => h.2.1.2 (e ▸ h.1.1)
  exact ⟨Nat.lt_of_le_of_ne (descend (backwards h.2.2)) (fun e => ne (p.inj e)),
    Nat.lt_of_le_of_ne (descend h.2.2) (fun e => ne (q.inj e.symm))⟩

end LinearMatroid.InversionMatch
