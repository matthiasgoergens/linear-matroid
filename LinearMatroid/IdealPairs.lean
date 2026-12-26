import LinearMatroid.IdealGap

/-! Count positive-connectivity slices. For the ideal completion,
restricting the endpoints of the slices to ideals costs nothing.
See IDEAL_PAIRS.md. -/
namespace LinearMatroid.IdealPairs
open Classical SwapComponents
noncomputable section
variable {α : Type}

def mix (A X Y : Mask α) : Mask α := fun x => (A x ∧ X x) ∨ (¬ A x ∧ Y x)

def fee (f : Mask α → Nat) (A X Y : Mask α) : Nat :=
  if f X + f Y < f (mix A X Y) + f (mix A Y X) then 1 else 0

inductive Walk (allow : Mask α → Prop) (f : Mask α → Nat) (A : Mask α) :
    Mask α → Nat → Prop
  | start {X} : allow X → Walk allow f A X 0
  | step {X Y n} : Walk allow f A X n → Sub X Y → allow Y →
      Walk allow f A Y (n + fee f A X Y)

def Cap (allow : Mask α → Prop) (f : Mask α → Nat) (A : Mask α) (k : Nat) :=
  ∀ X n, Walk allow f A X n → n ≤ k

def anySet (_ : Mask α) := True

def uncovered (xs : List α) (X I : Mask α) :=
  sizeOfMask (fun y => X y ∧ allItems y ∧ ¬ I y) xs

variable {X Y I J : Mask α}

theorem uncross (xs : List α) (h : Sub X Y) (I J : Mask α) :
    uncovered xs X (cap I J) + uncovered xs Y (cup I J) ≤
    uncovered xs X I + uncovered xs Y J := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    have := h z
    simp only [uncovered,sizeOfMask,tally,cap,cup] at *
    grind

theorem remix (xs : List α) (A X Y I J : Mask α) :
    uncovered xs (mix A X Y) (mix A I J) + uncovered xs (mix A Y X) (mix A J I) =
    uncovered xs X I + uncovered xs Y J := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [uncovered,sizeOfMask,tally] at *
    by_cases a : A z <;> simp only [mix,a] at * <;> grind

structure Completion (xs : List α) (p : α → α → Prop) (M N : Rank α) : Prop where
  agree : ∀ X, ideal p X → N.r X = M.r X
  upper : ∀ X I, ideal p I → N.r X ≤ M.r I + uncovered xs X I
  attain : ∀ X, ∃ I, ideal p I ∧ N.r X = M.r I + uncovered xs X I

theorem existsCompletion (M : Rank α) (p : α → α → Prop) (xs : List α)
    (nd : xs.Nodup) (full : ∀ x, x ∈ xs) : ∃ N, Completion xs p M N := by
  obtain ⟨N,agree,_,upper,attain⟩ := IdealExtension.extend (ideal p) M.r xs allItems nd
    (by unfold ideal; simp) (fun _ _ a b => idealsCup a b)
    (fun _ _ a b => idealsCap a b) M.zero
    (fun A J _ _ => Posterior.rankSubmod M xs full A J)
    (fun A J _ _ => IdealGap.lip M xs full A J)
  exact ⟨N,agree,upper,attain⟩

variable {xs : List α} {p : α → α → Prop} {M N : Rank α}
    {A : Mask α} {n k : Nat}

theorem nextOpt {f : Mask α → Nat}
    (submod : ∀ I J, f (cup I J) + f (cap I J) ≤ f I + f J)
    (upper : ∀ X I, ideal p I → N.r X ≤ f I + uncovered xs X I)
    (attain : ∀ X, ∃ I, ideal p I ∧ N.r X = f I + uncovered xs X I)
    (h : Sub X Y) (i : ideal p I) (e : N.r X = f I + uncovered xs X I) :
    ∃ K, ideal p K ∧ Sub I K ∧ N.r Y = f K + uncovered xs Y K := by
  obtain ⟨J,j,t⟩ := attain Y
  refine ⟨cup I J,idealsCup i j,fun _ q => Or.inl q,?_⟩
  have a := upper X _ (idealsCap i j)
  have b := upper Y _ (idealsCup i j)
  have sub : f (cup I J) + f (cap I J) ≤ f I + f J :=
    submod I J
  have := uncross xs h I J
  omega

theorem stepCost (c : Completion xs p M N) (full : ∀ x, x ∈ xs)
    (i : ideal p I) (j : ideal p J)
    (e : N.r X = M.r I + uncovered xs X I)
    (t : N.r Y = M.r J + uncovered xs Y J) :
    fee N.r A X Y ≤ fee N.r A I J := by
  rw [← c.agree _ i] at e
  rw [← c.agree _ j] at t
  have u : ∀ X I, N.r X ≤ N.r I + uncovered xs X I := IdealGap.lip N xs full
  have := u (mix A X Y) (mix A I J)
  have := u (mix A Y X) (mix A J I)
  have := remix xs A X Y I J
  unfold fee
  split <;> split <;> omega

theorem liftWalk (c : Completion xs p M N) (full : ∀ x, x ∈ xs)
    (w : Walk anySet N.r A X n) :
    ∃ I m, ideal p I ∧ N.r X = M.r I + uncovered xs X I ∧
      Walk (ideal p) N.r A I m ∧ n ≤ m := by
  induction w with
  | @start X _ =>
    obtain ⟨I,i,e⟩ := c.attain X
    exact ⟨I,0,i,e,.start i,Nat.le_refl _⟩
  | @step X Y n _ sub _ ih =>
    obtain ⟨I,m,i,e,w,h⟩ := ih
    obtain ⟨J,j,ij,t⟩ := nextOpt (Posterior.rankSubmod M xs full) c.upper c.attain sub i e
    exact ⟨J,_,j,t,.step w ij j,Nat.add_le_add h (stepCost c full i j e t)⟩

theorem exactCap (c : Completion xs p M N) (full : ∀ x, x ∈ xs) :
    Cap anySet N.r A k ↔ Cap (ideal p) N.r A k := by
  constructor
  · intro b X n w
    apply b X
    induction w with
    | start => exact .start trivial
    | step _ sub _ ih => exact .step ih sub trivial
  · intro b X n w
    obtain ⟨I,m,_,_,v,h⟩ := liftWalk c full w
    exact Nat.le_trans h (b I m v)

theorem sumCap {f g : Mask α → Nat} {l : Nat}
    (b : Cap anySet f A k) (d : Cap anySet g A l) :
    Cap anySet (fun X => f X + g X) A (k+l) := by
  intro X n w
  suffices ∃ i j, Walk anySet f A X i ∧ Walk anySet g A X j ∧ n ≤ i+j by
    obtain ⟨i,j,u,v,h⟩ := this
    exact Nat.le_trans h (Nat.add_le_add (b _ _ u) (d _ _ v))
  induction w with
  | start h => exact ⟨0,0,.start h,.start h,Nat.le_refl _⟩
  | @step X Y _ _ sub h ih =>
    obtain ⟨i,j,u,v,q⟩ := ih
    refine ⟨_,_,.step u sub h,.step v sub h,?_⟩
    unfold fee
    simp only [Nat.add_assoc]
    split <;> split <;> split <;> omega

/-- Rank given by the matroid union formula. -/
structure UnionRank (xs : List α) (M H N : Rank α) : Prop where
  upper : ∀ X I, N.r X ≤ M.r I + H.r I + uncovered xs X I
  attain : ∀ X, ∃ I, N.r X = M.r I + H.r I + uncovered xs X I

theorem unionCap {H : Rank α} {l : Nat} (u : UnionRank xs M H N)
    (full : ∀ x, x ∈ xs) (b : Cap anySet M.r A k) (d : Cap anySet H.r A l) :
    Cap anySet N.r A (k+l) := by
  let f := fun X => M.r X + H.r X
  have sm : ∀ I J, f (cup I J) + f (cap I J) ≤ f I + f J := by
    intro I J
    have h : ∀ T : Rank α, T.r (cup I J) + T.r (cap I J) ≤ T.r I + T.r J :=
      fun T => Posterior.rankSubmod T xs full I J
    have := h M
    have := h H
    unfold f; omega
  intro X n w
  suffices ∃ I m, N.r X = f I + uncovered xs X I ∧ Walk anySet f A I m ∧ n ≤ m by
    obtain ⟨I,m,_,v,h⟩ := this
    exact Nat.le_trans h (sumCap b d I m v)
  induction w with
  | @start X _ =>
    obtain ⟨I,e⟩ := u.attain X
    exact ⟨I,0,e,.start trivial,Nat.le_refl _⟩
  | @step X Y n _ sub _ ih =>
    obtain ⟨I,m,e,w,h⟩ := ih
    obtain ⟨J,_,ij,t⟩ := nextOpt (p := fun _ _ => False) sm
      (fun X I _ => u.upper X I)
      (fun X => by obtain ⟨K,a⟩ := u.attain X; exact ⟨K,by simp [ideal],a⟩)
      sub (by simp [ideal]) e
    refine ⟨J,_,t,.step w ij trivial,Nat.add_le_add h ?_⟩
    have z : ∀ X I, N.r X ≤ f I + uncovered xs X I := u.upper
    have := z (mix A X Y) (mix A I J)
    have := z (mix A Y X) (mix A J I)
    have := remix xs A X Y I J
    unfold fee
    split <;> split <;> omega

end
end LinearMatroid.IdealPairs
