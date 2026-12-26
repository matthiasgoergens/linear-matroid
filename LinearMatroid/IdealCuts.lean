import LinearMatroid.IdealBlocks

/-! Local rank defect for a live block, given a monotone numbering
of monochromatic runs. See IDEAL_CUTS.md. -/
namespace LinearMatroid.IdealCuts
open SwapComponents IdealBlocks
variable {α : Type} {M N : Rank α} {L F I J W : Mask α}
  {p : α → α → Prop} {k R : Nat}

/-- Telescope with natural numbers. -/
theorem grid (f : Nat → Nat → Nat) (a b : Nat)
    (cell : ∀ i j, i < a → j < b →
      f (i+1) j + f i (j+1) ≤ f i j + f (i+1) (j+1) + k) :
    f a 0 + f 0 b ≤ f 0 0 + f a b + a * b * k := by
  induction a with
  | zero => simp
  | succ a ih =>
    specialize ih fun i j hi hj => cell i j (by omega) hj
    have row : ∀ j, j ≤ b →
        f (a+1) 0 + f a j ≤ f a 0 + f (a+1) j + j * k := by
      intro j
      induction j with
      | zero => simp [Nat.add_comm]
      | succ j prev =>
        intro hj
        specialize prev (by omega)
        have := cell a j (by omega) (by omega)
        rw [Nat.succ_mul]
        omega
    have := row b (by omega)
    rw [Nat.succ_mul,Nat.add_mul]
    omega

/-- Local tests on full ideals, for all allowed oriented shores. -/
def CutBound (M : Rank α) (p : α → α → Prop) (cuts : Mask α → Prop) (k : Nat) :=
  ∀ A B, ideal p A → ideal p B → ∀ C, cuts C →
    (∀ x, A x → ¬ B x → C x) → (∀ x, B x → ¬ A x → ¬ C x) →
    M.r A + M.r B ≤ M.r (cap A B) + M.r (cup A B) + k

def corner (I J : Mask α) (r : α → Nat) (i j : Nat) : Mask α :=
  fun x => (I x ∧ J x) ∨ (I x ∧ r x < i) ∨ (J x ∧ r x < j)

theorem localise {cuts : Mask α → Prop} (test : CutBound M p cuts k)
    (xs : List α)
    (trace : ∀ A, ideal p A → M.r A = N.r (cap A L) + sizeOfMask (cap A F) xs)
    (r : α → Nat) (small : ∀ x, r x < R) (mono : ∀ x y, p x y → r x ≤ r y)
    (sep : ∀ x y, W x → ¬ W y → ∃ C, cuts C ∧
      (∀ z, r z = r x → C z) ∧ (∀ z, r z = r y → ¬ C z))
    (a : ideal p I) (b : ideal p J)
    (left : ∀ x, L x → I x → ¬ J x → W x)
    (right : ∀ x, L x → J x → ¬ I x → ¬ W x) :
    N.r (cap I L) + N.r (cap J L) ≤
      N.r (cap (cap I J) L) + N.r (cap (cup I J) L) + R * R * k := by
  let Z := corner I J r
  have good : ∀ i j, ideal p (Z i j) := by
    intro i j x y xy
    have h := mono x y xy
    have u := a x y xy
    have v := b x y xy
    unfold Z corner
    grind
  have step : ∀ i j, i < R → j < R →
      N.r (cap (Z (i+1) j) L) + N.r (cap (Z i (j+1)) L) ≤
      N.r (cap (Z i j) L) + N.r (cap (Z (i+1) (j+1)) L) + k := by
    intro i j _ _
    let A := Z (i+1) j
    let B := Z i (j+1)
    have c : cap A B = Z i j := by
      funext x; unfold cap A B Z corner; grind
    have d : cup A B = Z (i+1) (j+1) := by
      funext x; unfold cup A B Z corner; grind
    have da : ∀ x, A x → ¬ B x → I x ∧ ¬ J x ∧ r x = i := by
      intro x; unfold A B Z corner; grind
    have db : ∀ x, B x → ¬ A x → J x ∧ ¬ I x ∧ r x = j := by
      intro x; unfold A B Z corner; grind
    rw [← c,← d]
    change N.r (cap A L) + N.r (cap B L) ≤ _
    by_cases h : ∃ x, L x ∧ A x ∧ ¬ B x
    · by_cases g : ∃ y, L y ∧ B y ∧ ¬ A y
      · obtain ⟨x,lx,ax,bx⟩ := h
        obtain ⟨y,ly,by',ay⟩ := g
        obtain ⟨ix,jx,rx⟩ := da x ax bx
        obtain ⟨jy,iy,ry⟩ := db y by' ay
        obtain ⟨C,hC,u,v⟩ := sep x y (left x lx ix jx) (right y ly jy iy)
        have ia : ideal p A := good _ _
        have ib : ideal p B := good _ _
        have q := test A B ia ib C hC
          (fun z az bz => u z ((da z az bz).2.2.trans rx.symm))
          (fun z bz az => v z ((db z bz az).2.2.trans ry.symm))
        rw [trace _ ia,trace _ ib,trace _ (idealsCap ia ib),trace _ (idealsCup ia ib)] at q
        have := modular F A B xs
        omega
      · have e : cap (cap A B) L = cap B L := by funext z; unfold cap; grind
        have f : cap (cup A B) L = cap A L := by funext z; unfold cap cup; grind
        rw [e,f]; omega
    · have e : cap (cap A B) L = cap A L := by funext z; unfold cap; grind
      have f : cap (cup A B) L = cap B L := by funext z; unfold cap cup; grind
      rw [e,f]; omega
  have q := grid (k := k) (fun i j => N.r (cap (Z i j) L)) R R step
  have e : Z R 0 = I := by funext z; specialize small z; unfold Z corner; grind
  have f : Z 0 R = J := by funext z; specialize small z; unfold Z corner; grind
  have g : Z 0 0 = cap I J := by funext z; unfold Z corner cap; grind
  have h : Z R R = cup I J := by funext z; specialize small z; unfold Z corner cup; grind
  rwa [e,f,g,h] at q

/-- The number of changes on a chain ending at x. -/
inductive Changes (p : α → α → Prop) (c : α → Nat) : α → Nat → Prop
  | start (x) : Changes p c x 0
  | more {x y t} : Changes p c x t → p x y →
      Changes p c y (t + if c x = c y then 0 else 1)

private theorem greatest (P : Nat → Prop) (zero : P 0) (n : Nat) :
    ∃ i, P i ∧ i ≤ n ∧ ∀ j, P j → j ≤ n → j ≤ i := by
  induction n with
  | zero => exact ⟨0,zero,by omega,fun _ _ h => h⟩
  | succ n ih =>
    by_cases q : P (n+1)
    · exact ⟨_,q,by omega,fun _ _ h => h⟩
    obtain ⟨i,u,v,w⟩ := ih
    refine ⟨i,u,by omega,fun j hj le => w j hj ?_⟩
    have : j ≠ n+1 := by grind
    omega

theorem runs (c : α → Nat) (d h : Nat) (range : ∀ x, c x ≤ d)
    (bound : ∀ x i, Changes p c x i → i ≤ h) :
    ∃ r : α → Nat, (∀ x, r x < (d+1)*(h+1)) ∧
      (∀ x y, p x y → r x ≤ r y) ∧ (∀ x y, r x = r y → c x = c y) := by
  let g := fun x => greatest (Changes p c x) (.start x) h
  let l := fun x => (g x).choose
  have spec : ∀ x, Changes p c x (l x) ∧ l x ≤ h ∧
      ∀ j, Changes p c x j → j ≤ h → j ≤ l x := fun x => (g x).choose_spec
  let r := fun x => (d+1)*l x + c x
  have lt : ∀ x y, l x < l y → r x < r y := by
    intro x y xy
    have t := Nat.mul_le_mul_left (d+1) (show l x + 1 ≤ l y from xy)
    rw [Nat.mul_succ] at t
    unfold r
    have := range x
    omega
  refine ⟨r,?_,?_,?_⟩
  · intro x
    have := Nat.mul_le_mul_left (d+1) (spec x).2.1
    have := range x
    rw [Nat.mul_succ]
    unfold r; omega
  · intro x y xy
    have a := Changes.more (spec x).1 xy
    have t := (spec y).2.2 _ a (bound y _ a)
    by_cases e : c x = c y
    · simp only [e, ite_true, Nat.add_zero] at t
      exact Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.le_of_eq e)
    · simp only [e, ite_false] at t
      exact Nat.le_of_lt (lt x y t)
  · intro x y eq
    have e : l x = l y := by
      have := lt x y
      have := lt y x
      omega
    unfold r at eq
    rw [e] at eq
    omega

open LocalOrder

theorem survivors {cuts : Mask α → Prop} (test : CutBound M p cuts k)
    (xs : List α)
    (trace : ∀ A, ideal p A → M.r A = N.r (cap A L) + sizeOfMask (cap A F) xs)
    (loops : ∀ A, N.r A = N.r (cap A L))
    (tr : ∀ x y z, p x y → p y z → p x z)
    (c : α → Nat) (d h : Nat) (range : ∀ x, c x ≤ d)
    (bound : ∀ x i, Changes p c x i → i ≤ h)
    (branches : ∀ y, c y ≠ 0 → cuts (fun z => c z ≠ c y))
    (A U S : Mask α) (sub : Sub A U) (dis : ∀ x, S x → ¬ U x)
    (inside : ∀ x, S x → c x = 0) (outside : ∀ x, U x → ¬ A x → c x ≠ 0)
    (a : ideal (traceOrder p L) (cup A S)) (u : ideal (traceOrder p L) U)
    (ys : List α) (full : ∀ x, S x → x ∈ ys) :
    let m := (d+1)*(h+1)
    tally (fun x t => pick N A S x t ∧ ¬ pick N U S x t) ys ≤ m * m * k := by
  obtain ⟨I,i,ei⟩ := liftIdeal tr a
  obtain ⟨J,j,ej⟩ := liftIdeal tr u
  obtain ⟨r,small,mono,same⟩ := runs c d h range bound
  have q := localise (W := fun x => c x = 0) test xs trace r small mono
    (fun x y hx hy => ⟨_,branches y hy,
      fun z e => by rw [same z x e,hx]; exact Ne.symm hy,
      fun z e n => n (same z y e)⟩) i j
  have e : ∀ x, L x → (I x ↔ A x ∨ S x) ∧ (J x ↔ U x) := by
    intro x lx
    have a' := congrFun ei x
    have b' := congrFun ej x
    simp only [cap,cup,lx,and_true] at a' b'
    exact ⟨Iff.of_eq a',Iff.of_eq b'⟩
  have v := q (fun x lx ix jx => inside x (by
      have := e x lx; specialize sub x; grind))
    (fun x lx jx ix => outside x ((e x lx).2.mp jx)
      (fun ax => ix ((e x lx).1.mpr (.inl ax))))
  have f : cap (cap I J) L = cap A L := by
    funext x; specialize e x; specialize sub x; specialize dis x; unfold cap; grind
  have g : cap (cup I J) L = cap (cup U S) L := by
    funext x; specialize e x; specialize sub x; unfold cap cup; grind
  rw [ei,ej,f,g,← loops,← loops,← loops,← loops] at v
  exact survivorsOfDefect sub v ys full

end LinearMatroid.IdealCuts
