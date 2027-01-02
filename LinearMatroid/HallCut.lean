import LinearMatroid.HallDelay
import LinearMatroid.OverlapDistance

/-! Passing disjoint tests to ideal minors and detecting crossing dots. -/
namespace LinearMatroid.HallCut
open InversionMatch SwapComponents ExchangeCover DirectExchange OverlapDistance
variable {α : Type} {M : Rank α} {p q : Order α}
  {R A : α → α → Prop} {S X L D I : Mask α} {x y : α}

def active (L D : Mask α) : Mask α := fun i => ¬ L i ∧ ¬ D i
def induced (R : α → α → Prop) (L D : Mask α) (i j : α) :=
  active L D i ∧ active L D j ∧ R i j

def avoids (M : Rank α) (R A : α → α → Prop) (p : Order α) (S X : Mask α) :=
  ∀ y x, S y → X x → y ≠ x ∧ (A y x → p.pos x < p.pos y → ¬ edge M R y x)

variable (mono : ∀ F G, Sub F G → M.r F ≤ M.r G)

theorem liftEdge (lo : ideal R L) (hi : ideal R (fun i => ¬ D i))
    (hx : active L D x) (hy : active L D y)
    (e : edge (minor M mono L D) (induced R L D) x y) :
    edge M R x y := by
  obtain ⟨ne,J,hJ,ax,ay,sq⟩ := e
  have av (z : α) (hz : active L D z) (a : avail (induced R L D) J z) :
      avail R (trim L D J) z := by
    refine ⟨fun h => h.elim hz.1 (fun k => a.1 k.2),?_⟩
    intro i iz
    by_cases l : L i
    · exact Or.inl l
    have d := hi i z iz hz.2
    exact Or.inr ⟨d,a.2 i ⟨⟨l,d⟩,hz,iz⟩⟩
  refine ⟨ne,trim L D J,?_,av x hx ax,av y hy ay,?_⟩
  · intro i j ij h
    rcases h with lj|⟨dj,jm⟩
    · exact Or.inl (lo i j ij lj)
    by_cases l : L i
    · exact Or.inl l
    by_cases k : L j
    · exact Or.inl (lo i j ij k)
    have d := hi i j ij dj
    exact Or.inr ⟨d,hJ i j ⟨⟨l,d⟩,⟨k,dj⟩,ij⟩ jm⟩
  · simp only [minor,stepEq L D J x hx,stepEq L D (add y J) x hx,stepEq L D J y hy] at sq
    have := mono L (trim L D J) (fun _ h => Or.inl h)
    have := M.step x (trim L D J)
    have := M.step y (trim L D J)
    have := M.step x (add y (trim L D J))
    omega

theorem inheritTest (lo : ideal R L) (hi : ideal R (fun i => ¬ D i))
    (h : avoids M R A p S X) :
    avoids (minor M mono L D) (induced R L D) (induced A L D) p
      (fun i => S i ∧ active L D i)
      (fun i => X i ∧ win (minor M mono L D) p i) := by
  rintro i j ⟨si,ai⟩ ⟨xj,wj⟩
  have aj : active L D j := ((minorWin M mono L D p j).mp wj).1
  have f := h i j si xj
  exact ⟨f.1,fun ij lt e => f.2 ij.2.2 lt (liftEdge mono lo hi ai aj e)⟩

theorem keep (w : win M p x) (h : I x) :
    win (minor M mono (fun _ => False) (fun z => ¬ I z)) p x := by
  rw [minorWin M mono]
  exact ⟨⟨id,fun n => n h⟩, Rank.smaller (fun _ u => u.elim False.elim And.right) w⟩

theorem crossed (hp : respects R p) (hq : respects R q)
    (cut : ∀ i, I i ↔ q.pos i < j)
    (w : win M p x) (out : ¬ I x)
    (lost : ¬ win (minor M mono I (fun _ => False)) p x) :
    ∃ y, I y ∧ dot M p q x y ∧ edge M R x y ∧ p.pos x < p.pos y := by
  obtain ⟨y,d⟩ := existsDot w q
  have inside : I y := by
    apply Classical.byContradiction
    intro n
    apply lost
    rw [minorWin M mono]
    refine ⟨⟨out,id⟩,Rank.smaller ?_ d.1⟩
    rintro i (e|e)
    · have := (cut i).mp e
      have := mt (cut y).mpr n
      exact Or.inr (by omega)
    · exact Or.inl e.2
  have ne : x ≠ y := fun h => out (h.symm ▸ inside)
  obtain ⟨e,l,_⟩ := square hp hq d ne
  exact ⟨y,inside,d,e,l⟩

def inside (I Y : Mask α) : Mask α := fun x => Y x ∧ I x
def outside (I Y : Mask α) : Mask α := fun x => Y x ∧ ¬ I x

open Classical in
theorem splitCount (xs : List α) (I Y : Mask α) :
    sizeOfMask (inside I Y) xs + sizeOfMask (outside I Y) xs = sizeOfMask Y xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sizeOfMask,tally] at *
    by_cases i : I a <;> by_cases y : Y a <;>
      simp [inside,outside,i,y] at * <;> omega

/-- At least the original excess many X columns outside the ideal
are killed by contracting it. Each produces a different dot. -/
theorem gap (xs : List α) (I S X W : Mask α) (r k excess : Nat)
    (defect : r + excess ≤ sizeOfMask S xs + sizeOfMask X xs)
    (left : sizeOfMask (inside I S) xs + sizeOfMask (inside I X) xs ≤ k)
    (right : k + sizeOfMask (outside I S) xs +
      sizeOfMask (inside W (outside I X)) xs ≤ r) :
    excess ≤ sizeOfMask (outside W (outside I X)) xs := by
  have := splitCount xs I S
  have := splitCount xs I X
  have := splitCount xs W (outside I X)
  omega

theorem crossing (xs : List α) (hp : respects R p) (hq : respects R q)
    (cut : ∀ i, I i ↔ q.pos i < j) (wins : Sub X (win M p))
    (defect : M.r (fun _ => True) < sizeOfMask S xs + sizeOfMask X xs)
    (left : sizeOfMask (inside I S) xs + sizeOfMask (inside I X) xs ≤ M.r I)
    (right : M.r I + sizeOfMask (outside I S) xs +
      sizeOfMask (inside (win (minor M mono I (fun _ => False)) p) (outside I X)) xs
        ≤ M.r (fun _ => True)) :
    ∃ x y, X x ∧ ¬ I x ∧ I y ∧ dot M p q x y ∧ edge M R x y ∧ p.pos x < p.pos y := by
  let W := win (minor M mono I (fun _ => False)) p
  have h := gap xs I S X W _ _ 1 defect left right
  obtain ⟨x,⟨hx,n⟩,l⟩ : ∃ x, outside W (outside I X) x := by
    apply Classical.byContradiction
    intro none
    have eq : outside W (outside I X) = (fun _ => False) := by
      funext x
      exact propext ⟨fun k => none ⟨x,k⟩,False.elim⟩
    rw [eq] at h
    have zero : sizeOfMask (fun _ : α => False) xs = 0 := by
      clear h defect left right
      induction xs <;> simp_all [sizeOfMask,tally]
    omega
  obtain ⟨y,hy,d,e,lt⟩ := crossed mono hp hq cut (wins x hx) n l
  exact ⟨x,y,hx,n,hy,d,e,lt⟩


/-- In a restriction a target can become a second winner. Move it
to the column side if the target set has no internal inversion. -/
theorem transfer (h : avoids M R A p S X) (U : Mask α)
    (ordered : ∀ i j, S i → S j → A i j → p.pos i < p.pos j) :
    avoids M R A p (outside U S) (fun i => X i ∨ inside U S i) := by
  rintro i j ⟨si,nu⟩ (xj|⟨sj,uj⟩)
  · exact h i j si xj
  · exact ⟨fun eq => nu (eq.symm ▸ uj),
      fun a lt => False.elim (Nat.lt_asymm (ordered i j si sj a) lt)⟩

open Classical in
theorem transferSize (h : avoids M R A p S X) (U : Mask α) (xs : List α) :
    sizeOfMask (outside U S) xs + sizeOfMask (fun i => X i ∨ inside U S i) xs =
    sizeOfMask S xs + sizeOfMask X xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have dis : S a → ¬ X a := fun s x => (h a a s x).1 rfl
    simp only [sizeOfMask,tally] at *
    by_cases x : X a <;> by_cases s : S a <;> by_cases u : U a <;>
      simp [inside,outside,x,s,u] at * <;> omega

end LinearMatroid.HallCut
