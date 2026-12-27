import LinearMatroid.TargetPivot

/-! Local forcing strategies for the two sides of a target pivot.
Loss witnesses are spanning sets below the target. Win witnesses
are supersets of the cheaper prefix which still do not span it. -/
namespace LinearMatroid.TargetGame
open InversionMatch ParallelScores DotCells TargetPivot SlotColumns HiddenHierarchy
variable {α : Type}

def offer (M : Rank α) (p q : Order α) (b y : α) :=
  p.pos y < p.pos b ∧ fund M q y b

def reply (M : Rank α) (p q : Order α) (b y j : α) :=
  p.pos b < p.pos j ∧ fund M q y j

variable (M : Rank α) (xs : List α) (full : ∀ i, i ∈ xs)
include xs full

theorem lossMove (p q : Order α) (b : α) (mem : win M q b)
    (L : Mask α) (low : Sub L (before p b)) (sp : Closed M L b) :
    ∃ y, offer M p q b y ∧ L y ∧ ¬ win M q y := by
  have bb : fund M q b b := by
    apply Classical.byContradiction
    intro bad
    have sub : Sub (fund M q b) (before q b) := fun i hi =>
      Nat.lt_of_le_of_ne ((canonical xs full M q).early b i hi)
        (fun eq => bad (q.inj eq ▸ hi))
    exact Nat.not_lt_of_ge ((canonical xs full M q).span b) (Rank.smaller sub mem)
  apply Classical.byContradiction
  intro no
  apply outside M q b b bb
  apply through M xs full _ sp
  intro y h
  have l : p.pos y < p.pos b := low y h
  by_cases m : win M q y
  · exact closedMem M ⟨m,fun eq => by subst y; omega⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt
    (fun a => no ⟨y,⟨l,mem,a⟩,h,m⟩)) (M.step _ _).1

theorem avoids (q : Order α) (y b : α) (e : fund M q y b)
    (W : Mask α) (yes : W y) (no : ¬Closed M W b) :
    ∃ j, fund M q y j ∧ j ≠ b ∧ ¬W j := by
  let A := drop (fund M q y) b
  have inc : M.r A < M.r (add y A) :=
    Rank.smaller (fun _ h => ⟨h.1.1,h.2⟩) e.2
  have eq : add b A = fund M q y := by funext i; simp only [A,drop,add]; grind
  have span : M.r (add y (fund M q y)) ≤ M.r (fund M q y) := (canonical xs full M q).span y
  rw [← eq,show add y (add b A) = add b (add y A) by funext i; simp [add,or_left_comm]] at span
  apply Classical.byContradiction
  intro bad
  have sub : Sub (add y A) W := by
    intro i hi
    rcases hi with rfl|a
    · exact yes
    exact Classical.byContradiction (fun h => bad ⟨i,a.1,a.2,h⟩)
  have gain : M.r W < M.r (add b W) :=
    Nat.lt_of_le_of_ne (M.step b W).1 (Ne.symm no)
  have := M.step b A
  have d := Rank.smaller sub gain
  omega

theorem winMove (p q : Order α) (b y : α) (a : offer M p q b y)
    (W : Mask α) (large : Sub (before p b) W) (no : ¬Closed M W b) :
    ∃ j, reply M p q b y j ∧ ¬ W j := by
  obtain ⟨j,e,ne,h⟩ := avoids M xs full q y b a.2 W (large y a.1) no
  have lt : p.pos b < p.pos j := Nat.lt_of_le_of_ne
    (Nat.le_of_not_gt (fun g => h (large j g))) (fun eq => ne (p.inj eq.symm))
  exact ⟨j,⟨lt,e⟩,h⟩

theorem endLoss (p q : Order α) (b y : α) (a : offer M p q b y)
    (stuck : ∀ j, ¬reply M p q b y j) :
    ∃ L, Sub L (before p b) ∧ Closed M L b ∧ Sub L (add y (win M q)) := by
  let L := fun i => before p b i ∧ add y (win M q) i
  refine ⟨L,fun _ h => h.1,?_,fun _ h => h.2⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,e,ne,h⟩ := avoids M xs full q y b a.2 L ⟨a.1,.inl rfl⟩ bad
  exact stuck j ⟨Nat.lt_of_le_of_ne (Nat.le_of_not_gt
    (fun g => h ⟨g,.inr e.1⟩)) (fun eq => ne (p.inj eq.symm)),e⟩

theorem endWin (p q : Order α) (b : α) (mem : win M q b)
    (stuck : ∀ y, ¬offer M p q b y) :
    ∃ W, Sub (before p b) W ∧ ¬Closed M W b ∧ Sub (drop (win M q) b) W := by
  let W := fun i => before p b i ∨ drop (win M q) b i
  refine ⟨W,fun _ h => .inl h,?_,fun _ h => .inr h⟩
  intro sp
  have bb : fund M q b b := by
    apply Classical.byContradiction
    intro bad
    have sub : Sub (fund M q b) (before q b) := fun i hi =>
      Nat.lt_of_le_of_ne ((canonical xs full M q).early b i hi)
        (fun eq => bad (q.inj eq ▸ hi))
    exact Nat.not_lt_of_ge ((canonical xs full M q).span b) (Rank.smaller sub mem)
  apply outside M q b b bb
  apply through M xs full _ sp
  intro i h
  rcases h with a|a
  · exact Nat.le_antisymm (Nat.le_of_not_gt
      (fun g => stuck i ⟨a,mem,g⟩)) (M.step _ _).1
  exact closedMem M a

end LinearMatroid.TargetGame
