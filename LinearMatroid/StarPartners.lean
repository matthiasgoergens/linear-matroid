import LinearMatroid.PrivateSpectral

/-! Binary boundary columns and the partners forced between two stars.
Masks are predicates. The row calculations work in every layer. -/
namespace LinearMatroid.StarPartners
variable {α : Type}

def del (S : α → Prop) (a : α) := fun z => S z ∧ z ≠ a
def put (S : α → Prop) (i : α) := fun z => S z ∨ z = i
def face (S T : α → Prop) := ∃ a, S a ∧ T = del S a
def alt (S : α → Prop) (i a : α) := put (del S a) i
def term (S T : α → Prop) (i a : α) := S a ∧ face (alt S i a) T

variable {S T X Y : α → Prop} {i j a b : α}

/-- Each star column has a private row among the rows omitting i. -/
theorem privateRow (xi : X i) (yi : Y i) : face Y (del X i) ↔ X = Y := by
  constructor
  · rintro ⟨z,_,e⟩
    have h : z = i := by
      apply Classical.byContradiction; intro ne
      have : del X i i := e.symm ▸ (show del Y z i from ⟨yi,Ne.symm ne⟩)
      exact this.2 rfl
    subst z
    funext x
    apply propext
    have := congrFun e x
    unfold del at *
    grind
  · rintro rfl
    exact ⟨i,xi,rfl⟩

/-- On a row omitting i the cone sum has exactly the original entry. -/
theorem outside (si : ¬ S i) (ti : ¬ T i) :
    term S T i a ↔ S a ∧ T = del S a := by
  constructor
  · rintro ⟨sa,z,_,rfl⟩
    have e : z = i := by
      apply Classical.byContradiction; intro ne
      exact ti ⟨Or.inr rfl, Ne.symm ne⟩
    subst z
    refine ⟨sa,?_⟩
    funext x
    apply propext
    unfold alt put del
    grind
  · rintro ⟨sa,rfl⟩
    refine ⟨sa,i,Or.inr rfl,?_⟩
    funext x
    apply propext
    unfold alt put del
    grind

/-- On a row containing i, if one summand contributes then exactly
two do, deleting the two absent elements in opposite orders. -/
theorem inside (si : ¬ S i) (ti : T i) (h : term S T i a) :
    ∃ b, b ≠ a ∧ ∀ c, term S T i c ↔ c = a ∨ c = b := by
  obtain ⟨sa,b,sb,rfl⟩ := h
  have nb := ti.2
  have s : S b ∧ b ≠ a := sb.resolve_right (Ne.symm nb)
  refine ⟨b,s.2,fun c => ?_⟩
  constructor
  · rintro ⟨sc,u,_,e⟩
    have ea := congrFun e a
    have eb := congrFun e b
    have ec := congrFun e c
    unfold alt put del at *
    grind
  · rintro (rfl|rfl)
    · exact ⟨sa,b,sb,rfl⟩
    · refine ⟨s.1,a,Or.inl ⟨sa,Ne.symm s.2⟩,?_⟩
      funext x
      apply propext
      unfold alt put del
      grind

/-- In the changed submatrix, each nonstar label has a unique term. -/
theorem partner (yj : Y j) (xj : ¬ X j)
    (h : ∃ a, Y a ∧ X = alt Y i a) : X = alt Y i j := by
  obtain ⟨a,_,rfl⟩ := h
  have : a = j := by
    apply Classical.byContradiction; intro ne
    exact xj (Or.inl ⟨yj,Ne.symm ne⟩)
  rw [this]

theorem recover (xi : X i) (xj : ¬ X j) : alt (alt X j i) i j = X := by
  funext a
  apply propext
  unfold alt put del
  grind

theorem address (xi : X i) (xj : ¬ X j) (Yeq : Y = alt X j i) :
    (∀ z, X z ∧ ¬ Y z ↔ z = i) ∧ (∀ z, Y z ∧ ¬ X z ↔ z = j) := by
  subst Y
  unfold alt put del
  grind


theorem uniqueDeletion (sa : S a) (e : del S a = del S b) : a = b := by
  have := congrFun e a
  unfold del at *
  grind

/-- An ordered partner comparison determines the unordered pair
of star indices that could have produced it. -/
theorem fingerprint {u v : α} (xi : X i) (xj : ¬ X j) (xu : X u) (xv : ¬ X v)
    (eq : alt X j i = alt X v u) : i = u ∧ j = v := by
  have a := address xi xj eq.symm
  have b := address xu xv (rfl : alt X v u = _)
  exact ⟨(b.1 i).mp ((a.1 i).mpr rfl), (b.2 j).mp ((a.2 j).mpr rfl)⟩

/-- Charge a crossing matching to the smaller part at a split.
The accumulated charges are bounded by the number of elements
times the integer logarithm of the root size. -/
inductive Split : Nat → Nat → Prop where
  | stop (n : Nat) : Split n 0
  | fork {a b x y z : Nat} : Split a x → Split b y → z ≤ a → z ≤ b →
      Split (a+b) (x+y+z)

private theorem lg {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases z : a = 0
  · simp [z]
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b.log2+1 ≤ a.log2 by omega)
  have := Nat.log2_self_le z
  have := Nat.lt_log2_self (n := b)
  omega

theorem capacity {n q : Nat} (h : Split n q) : q ≤ n*n.log2 := by
  induction h with
  | stop => omega
  | @fork a b x y z _ _ za zb hx hy =>
    rw [Nat.add_mul]
    have f (s : Nat) (hs : 0 < s) (sm : 2*s ≤ a+b) :
        s*s.log2 + s ≤ s*(a+b).log2 := by
      have m := lg sm
      rw [Nat.log2_two_mul (by omega)] at m
      simpa [Nat.mul_add] using Nat.mul_le_mul_left s m
    have := Nat.mul_le_mul_left a (lg (show a ≤ a+b by omega))
    have := Nat.mul_le_mul_left b (lg (show b ≤ a+b by omega))
    by_cases h : 0 < z
    · rcases Nat.le_total a b with e|e
      · have := f a (by omega) (by omega)
        omega
      · have := f b (by omega) (by omega)
        omega
    omega


/-- The capacity certificate uses only the two directed rates and
the edge mass normalised by the probability of a split. -/
inductive Edges : Rat → Rat → Rat → Rat → Prop where
  | empty : Edges 0 0 0 0
  | add {cost m f b} (w u v : Rat) (pos : 0 ≤ w) : Edges cost m f b →
    Edges (w+cost) (w*(u+v)+m) (w*(u+v)*u+f) (w*(u+v)*v+b)

theorem moments {cost m f b : Rat} (h : Edges cost m f b) :
    PrivateSpectral.Moments cost (f+b) m := by
  induction h with
  | empty => rw [show (0:Rat)+0 = 0 by grind]; exact PrivateSpectral.Moments.empty
  | @add a m f b w u v pos _ ih =>
    have r := PrivateSpectral.Moments.step w 1 (u+v) pos ih
    rw [show w*1*1+a = w+a by grind, show w*1*(u+v)+m = w*(u+v)+m by grind,
      show w*(u+v)*(u+v)+(f+b) = w*(u+v)*u+f+(w*(u+v)*v+b) by grind] at r
    exact r

theorem repeatBound {cost m f b cap : Rat} (h : Edges cost m f b)
    (eq : f = b) (bound : 2*cost ≤ cap) (pos : 0 ≤ f) :
    m*m ≤ cap*f := by
  have := PrivateSpectral.cauchy (moments h)
  have := Rat.mul_le_mul_of_nonneg_right bound pos
  grind

/-- Two directed exchanges possible at only one target each
force a substitution between candidate membership signatures. -/
theorem signature (X Y : α → Prop) (i j : α)
    (xi : X i) (yi : ¬ Y i) (xj : ¬ X j) (yj : Y j)
    (f : ∀ z, Y z → ¬ X z → z = j) (b : ∀ z, X z → ¬ Y z → z = i) :
    Y = alt X j i := by
  funext z
  apply propext
  unfold alt put del
  grind

end LinearMatroid.StarPartners
