import LinearMatroid.BatchSpill
import LinearMatroid.DotCells
import LinearMatroid.WitnessCut

/-! Reorder the erroneous guesses while preserving the untouched answer. -/
namespace LinearMatroid.BatchWindows
open Classical InversionMatch DotCells Nomination BatchSpill WitnessCut
noncomputable section
variable {α : Type} {M : Rank α} {p q v : Order α} {C D : Mask α}

def safe (M : Rank α) (p q : Order α) (C D : Mask α) :=
  ∀ z b, fund M p z b → q.pos z < q.pos b → C z ∧ ¬win M p z ∧ D b

def errorAt (M : Rank α) (p : Order α) (C D : Mask α) (x : α) :=
  (C x ∧ ¬win M p x) ∨ (D x ∧ win M p x)

theorem changes (xs : List α) (full : ∀ x, x ∈ xs)
    (s : safe M p q C D) (x : α) (h : ¬ (win M p x ↔ win M q x)) :
    errorAt M p C D x := by
  apply Classical.byContradiction
  intro no
  let cell : Mask α := fun y => x = y
  have keep : Respects (canonical xs full M p) q cell := by
    intro z b f lt
    obtain ⟨c,w,d⟩ := s z b f lt
    have wb := (show fund M p z b from f).1
    unfold cell
    unfold errorAt at no
    grind
  by_cases w : win M p x
  · obtain ⟨y,e,_⟩ := matching w (show ¬win M q x by grind)
    have eq : x = y := pathCell xs full (canonical xs full M p) cell keep e.2.2 rfl
    exact e.2.1.2 (eq ▸ w)
  obtain ⟨y,e,_⟩ := matching (show win M q x by grind) w
  have ne : ¬cell y := fun eq => w (Eq.mpr (congrArg (win M p) eq) e.2.1.1)
  have k : Respects (canonical xs full M p) q (fun z => ¬cell z) :=
    fun z b f lt => not_congr (keep z b f lt)
  exact pathCell xs full (canonical xs full M p) _ k (reversePair e).2.2 ne rfl

theorem maximum (xs : List α) (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (apart : ∀ x, C x → ¬D x)
    (s : safe M p q C D) (t : safe M p v C D)
    (front : ∀ c d, C c → ¬win M p c → D d → win M p d →
      v.pos c < v.pos d → q.pos c < q.pos d) :
    count xs (fun x => C x ∧ win M v x) ≤ count xs (fun x => C x ∧ win M q x) := by
  let E := fun x y => C x ∧ paired M v q x y
  have le := injectCount E (fun x => C x ∧ win M v x ∧ ¬win M q x)
      (fun x => C x ∧ win M q x ∧ ¬win M v x) xs xs nd
      (by
        intro x h
        obtain ⟨y,e,_⟩ := matching h.2.1 h.2.2
        exact ⟨y,h.1,e⟩)
      (by
        intro x z y a b
        exact endpoint (reversePair a.2).2.2 (reversePair b.2).2.2 a.2.1.2 b.2.1.2)
      (by
        rintro x y ⟨cx,e⟩
        refine ⟨full y,?_,e.2.1⟩
        apply Classical.byContradiction
        intro no
        obtain ⟨a,b⟩ := e.1
        obtain ⟨c,d⟩ := e.2.1
        have nx : ¬win M p x := by
          intro w
          have := changes xs full s x (by grind)
          unfold errorAt at this
          exact apart x cx (by grind)
        have wy : win M p y := by
          apply Classical.byContradiction
          intro l
          have := changes xs full s y (by grind)
          unfold errorAt at this
          grind
        have dy := changes xs full t y (by grind)
        unfold errorAt at dy
        have rev := inversion e
        have := front x y cx nx (by grind) wy rev.1
        omega)
  have split (ys : List α) (a b : Order α) :
      count ys (fun x => C x ∧ win M a x) =
      count ys (fun x => C x ∧ win M a x ∧ ¬win M b x) +
      count ys (fun x => C x ∧ win M a x ∧ win M b x) := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      by_cases l : C x <;> by_cases j : win M a x <;> by_cases k : win M b x <;>
        simp [count,l,j,k] at * <;> omega
  rw [split xs v q,split xs q v]
  have eq : (fun x => C x ∧ win M v x ∧ win M q x) =
      (fun x => C x ∧ win M q x ∧ win M v x) := by funext x; exact propext (by grind)
  rw [eq]
  omega

/-- List in decreasing q order. Its suffix gives the cheaper predecessors. -/
def sortedBy (q : Order α) (xs : List α) :=
  ∀ x t a, xs = a ++ x::t → ∀ y, y ∈ t ↔ q.pos y < q.pos x

theorem spillBound (xs : List α) (full : ∀ x, x ∈ xs) (order : sortedBy q xs)
    (apart : ∀ x, C x → ¬D x) (s : safe M p q C D) :
    tally (fun x t => allowed C D x ∧ ¬ (win M p x ↔ rest M C D x t)) xs +
      tally (fun x _ => ¬ (win M p x ↔ win M q x)) xs +
      sizeOfMask C xs + M.r allItems ≤
    tally (fun x _ => errorAt M p C D x) xs + M.r C + M.r (outside D) := by
  have eq (ys : List α) (ord : sortedBy q ys) :
      tally (fun x t => allowed C D x ∧ ¬ (win M p x ↔ rest M C D x t)) ys +
        tally (fun x _ => ¬ (win M p x ↔ win M q x)) ys + wrong M C D ys =
      spill M C D ys + tally (fun x _ => errorAt M p C D x) ys := by
    induction ys with
    | nil => rfl
    | cons x t ih =>
      have prev := ih (fun z u a h => ord z u (x::a) (by simp [h]))
      have head : truth M x t ↔ win M q x := by
        have seteq : seen allItems t = (fun y => q.pos y < q.pos x) := by
          funext y
          simp only [seen,allItems,and_true]
          exact propext (ord x t [] rfl y)
        simp only [truth,takeItem,allItems,true_and,seteq,win]
      have sub := changes xs full s x
      have := apart x
      simp only [spill,wrong,tally,errorAt,allowed] at prev sub ⊢
      grind
  have := eq xs order
  have := exactBill M C D apart xs full
  omega

/-- A failed attempt to put c before d has a blocker on each side.
Both are untouched, so the two orders must agree on their comparison. -/
theorem frontOfBlockers (t : safe M p v C D)
    (fixed : ∀ x y, allowed C D x → allowed C D y → p.pos x < p.pos y → v.pos x < v.pos y)
    (block : ∀ c d, C c → ¬win M p c → D d → win M p d → ¬q.pos c < q.pos d →
      ∃ x y, allowed C D x ∧ allowed C D y ∧ p.pos x < p.pos y ∧
        fund M p x d ∧ fund M p c y) :
    ∀ c d, C c → ¬win M p c → D d → win M p d →
      v.pos c < v.pos d → q.pos c < q.pos d := by
  intro c d hc lc hd wd lt
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,ax,ay,xy,xd,cy⟩ := block c d hc lc hd wd no
  have := fixed x y ax ay xy
  have dx : ¬v.pos x < v.pos d := fun h => ax.1 (t x d xd h).1
  have yc : ¬v.pos c < v.pos y := fun h => ay.2 (t c y cy h).2.2
  omega

end
end LinearMatroid.BatchWindows
