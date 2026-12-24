import LinearMatroid.ReachMinor

/-! Compress long comparison paths into a graph on the retained keys.
Only actual, defined extrema occur in the layer relations. -/
namespace LinearMatroid.PathHalving
open ReachMinor
variable {V : Type} {E F : V → V → Prop}

inductive Steps (E : V → V → Prop) (x : V) : Nat → V → Prop
  | zero : Steps E x 0 x
  | step {k y z} : Steps E x k y → E y z → Steps E x (k+1) z

theorem Steps.walk {x y : V} {k : Nat} (h : Steps E x k y) : Walk E x y := by
  induction h with
  | zero => exact .refl
  | step _ e ih => exact .step ih e

theorem Steps.split {x y : V} {k j : Nat} (h : Steps E x (k+j) y) :
    ∃ w, Steps E x k w ∧ Steps E w j y := by
  induction j generalizing y with
  | zero => exact ⟨y,h,.zero⟩
  | succ j ih =>
    cases h with
    | step p e =>
      obtain ⟨w,a,b⟩ := ih p
      exact ⟨w,a,.step b e⟩

theorem Steps.prepend {x y z : V} {k : Nat} (e : E x y) (h : Steps E y k z) :
    Steps E x (k+1) z := by
  induction h with
  | zero => exact .step .zero e
  | step _ g ih => exact .step ih g

theorem Steps.rev {x y : V} {k : Nat} (h : Steps E x k y) :
    Steps (flip E) y k x := by
  induction h with
  | zero => exact .zero
  | step _ e ih => exact Steps.prepend e ih

theorem back {x y : V} (p : Walk (flip F) x y) : Walk F y x := by
  induction p with
  | refl => exact .refl
  | step _ e ih => exact (Walk.step (E := F) Walk.refl e).trans ih

/-- A selected extremum at each nonempty cell. It must have an input
attaining it and dominate every input via a retained edge or equality. -/
structure Layers (E F : V → V → Prop) (k : Nat) where
  cell : Nat → V → V → Prop
  send : ∀ i, i < k → ∀ x y v, E x y → cell i x v →
    ∃ w, cell (i+1) y w ∧ Walk F v w
  attained : ∀ i, i < k → ∀ y w, cell (i+1) y w →
    ∃ x, E x y ∧ cell i x w
  mono : ∀ x y v, E x y → cell 0 y v → ∃ u, cell 0 x u ∧ Walk F u v
  unique : ∀ x u v, cell 0 x u → cell 0 x v → u = v

variable {k : Nat}

theorem Layers.forward (L : Layers E F k) {x y u : V} {j : Nat} (le : j ≤ k)
    (p : Steps E x j y) (a : L.cell 0 x u) :
    ∃ v, L.cell j y v ∧ Walk F u v := by
  induction p with
  | zero => exact ⟨u,a,.refl⟩
  | step _ e ih =>
    obtain ⟨w,c,t⟩ := ih (by omega)
    obtain ⟨v,b,r⟩ := L.send _ le _ _ _ e c
    exact ⟨v,b,t.trans r⟩

theorem Layers.source (L : Layers E F k) {y v : V} {j : Nat} (le : j ≤ k)
    (m : L.cell j y v) : ∃ x, Steps E x j y ∧ L.cell 0 x v := by
  induction j generalizing y with
  | zero => exact ⟨y,.zero,m⟩
  | succ j ih =>
    obtain ⟨w,e,c⟩ := L.attained _ le _ _ m
    obtain ⟨x,p,a⟩ := ih (by omega) c
    exact ⟨x,.step p e,a⟩

theorem Layers.lift (L : Layers E F k) {x y v : V}
    (p : Walk E x y) (a : L.cell 0 y v) :
    ∃ u, L.cell 0 x u ∧ Walk F u v := by
  induction p generalizing v with
  | refl => exact ⟨v,a,.refl⟩
  | step _ e ih =>
    obtain ⟨w,c,r⟩ := L.mono _ _ _ e a
    obtain ⟨u,b,t⟩ := ih c
    exact ⟨u,b,t.trans r⟩

variable (L : Layers E F k) (R : Layers (flip E) (flip F) k)

/-- The hit can lie outside the path. -/
def Hit (L : Layers E F k) (rank : V → Nat) :=
  ∀ x y, Steps E x k y → ∃ u, L.cell 0 x u ∧ rank u ≤ rank y

theorem bridgeValid (rank : V → Nat) (cap : Nat) (bound : ∀ v, rank v ≤ cap)
    (lo : Hit L rank) (hi : Hit R (fun v => cap - rank v))
    {m u v : V} (a : L.cell k m u) (b : R.cell k m v) :
    rank u ≤ rank m ∧ rank m ≤ rank v := by
  obtain ⟨x,p,c⟩ := L.source (Nat.le_refl _) a
  obtain ⟨y,q,d⟩ := R.source (Nat.le_refl _) b
  obtain ⟨u',e,h⟩ := lo x m p
  obtain ⟨v',f,g⟩ := hi y m q
  have := L.unique x u u' c e
  have := R.unique y v v' d f
  subst u'; subst v'
  change cap - rank v ≤ cap - rank m at g
  have := bound m
  have := bound v
  exact ⟨h,by omega⟩

def projected (x y : V) :=
  ∃ u v, L.cell 0 x u ∧ R.cell 0 y v ∧ Walk F u v

theorem sampled {x m y : V} (p : Walk E x m) (q : Walk E m y)
    (a : L.cell 0 m m) (b : R.cell 0 m m) : projected L R x y := by
  obtain ⟨u,c,s⟩ := L.lift p a
  obtain ⟨v,d,t⟩ := R.lift (back (F := flip E) q) b
  exact ⟨u,v,c,d,s.trans (back t)⟩

theorem longPath (lo : ∀ x y, Steps E x k y → ∃ u, L.cell 0 x u)
    (hi : ∀ x y, Steps (flip E) x k y → ∃ v, R.cell 0 x v)
    (bridge : ∀ m u v, L.cell k m u → R.cell k m v → Walk F u v)
    {x y : V} {n : Nat} (len : k+k ≤ n) (p : Steps E x n y) :
    projected L R x y := by
  let j := n - (k+k)
  have eq : n = j + (k+k) := by unfold j; omega
  rw [eq] at p
  obtain ⟨a,r,t⟩ := Steps.split (k := j) p
  obtain ⟨m,s,w⟩ := Steps.split (k := k) t
  obtain ⟨u,b⟩ := lo a m s
  obtain ⟨v,c⟩ := hi y m w.rev
  obtain ⟨u',e,l⟩ := L.lift r.walk b
  obtain ⟨f,d,o⟩ := L.forward (Nat.le_refl _) s b
  obtain ⟨g,h,i⟩ := R.forward (Nat.le_refl _) w.rev c
  exact ⟨u',v,e,c,l.trans (o.trans ((bridge m f g d h).trans (back i)))⟩

end LinearMatroid.PathHalving
