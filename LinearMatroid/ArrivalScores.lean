import Std

/-! Splitting a descending graph sweep by the maximum reachable mark.
The arguments also apply to hyperedges and simultaneous arrivals. -/
namespace LinearMatroid.ArrivalScores
variable {E V : Type} (touch : E → V → Prop)

inductive Path (onE : E → Prop) (u : V) : V → Prop where
  | nil : Path onE u u
  | step {x y : V} (e : E) (p : Path onE u x)
      (live : onE e) (a : touch e x) (b : touch e y) : Path onE u y

variable {touch} {A B : E → Prop} {u v z : V}

theorem append (p : Path touch A u v) (q : Path touch A v z) :
    Path touch A u z := by
  induction q with
  | nil => exact p
  | step e _ h a b ih => exact .step e ih h a b

theorem rev (p : Path touch A u v) : Path touch A v u := by
  induction p with
  | nil => exact .nil
  | step e _ h a b ih => exact append (.step e .nil h b a) ih

theorem widen (p : Path touch A u v) (inc : ∀ e, A e → B e) :
    Path touch B u v := by
  induction p with
  | nil => exact .nil
  | step e _ h a b ih => exact .step e ih (inc e h) a b

variable (touch) (w : E → Nat) (mark : V → Nat) (k : Nat)

def active (w : E → Nat) (t : Nat) (e : E) := t ≤ w e

def lit (t : Nat) (x : V) := ∃ y, k ≤ mark y ∧ Path touch (active w t) y x

def high (e : E) := ∃ x, touch e x ∧ lit touch w mark k (w e) x

def upper (t : Nat) (e : E) := active w t e ∨ ¬high touch w mark k e
def lower (t : Nat) (e : E) := active w t e ∧ ¬high touch w mark k e

/-- An inactive low edge cannot touch an already lit vertex. -/
theorem noLeak {t : Nat} {x : V} {e : E} (l : lit touch w mark k t x)
    (inc : touch e x) (a : upper touch w mark k t e) : active w t e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨y,m,p⟩ := l
  exact (a.resolve_left no) ⟨x,inc,y,m,widen p (by unfold active at *; grind)⟩

/-- In the upper recursion every low edge is present from the start.
The entire component of a high mark is unchanged at every threshold. -/
theorem fromMark {t : Nat} {x y : V} (m : k ≤ mark y)
    (p : Path touch (upper touch w mark k t) y x) : Path touch (active w t) y x := by
  induction p with
  | nil => exact .nil
  | step e _ h a b ih =>
    exact .step e ih (noLeak touch w mark k ⟨y,m,ih⟩ a h) a b

theorem highComponent {t : Nat} {x y : V} (l : lit touch w mark k t x) :
    Path touch (upper touch w mark k t) x y ↔ Path touch (active w t) x y := by
  obtain ⟨z,m,p⟩ := l
  refine ⟨fun q => append (rev p) ?_, fun q => widen q (fun _ a => Or.inl a)⟩
  exact fromMark touch w mark k m (append (widen p (fun _ a => Or.inl a)) q)

/-- A component not yet lit contains no active high edge. -/
theorem lowComponent {t : Nat} {x y : V} (l : ¬lit touch w mark k t x) :
    Path touch (lower touch w mark k t) x y ↔ Path touch (active w t) x y := by
  refine ⟨fun p => widen p (fun _ a => a.1),?_⟩
  intro p
  induction p with
  | nil => exact .nil
  | step e q h a b ih =>
    refine .step e ih ⟨h,?_⟩ a b
    rintro ⟨u,c,z,m,r⟩
    exact l ⟨z,m,append (.step e (widen r (fun i f => Nat.le_trans h f)) h c a) (rev q)⟩

/-- Choose any endpoint as the query vertex. -/
theorem classify {e : E} {x : V} (a : touch e x) :
    high touch w mark k e ↔ lit touch w mark k (w e) x := by
  refine ⟨?_,fun h => ⟨x,a,h⟩⟩
  rintro ⟨y,b,z,m,p⟩
  exact ⟨z,m,.step e p (Nat.le_refl _) b a⟩

end LinearMatroid.ArrivalScores
