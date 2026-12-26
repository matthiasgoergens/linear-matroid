import LinearMatroid.IdealGap
import LinearMatroid.GapComponents

/-! Integral representatives below demands, with a global error allowance.
No rank completion or abstract matching theorem is assumed. -/
namespace LinearMatroid.IdealTickets
open Classical SwapComponents Freeze
noncomputable section
variable {α : Type}

private theorem largest (P : Mask α → Prop) (xs : List α)
    (start : ∃ S, P S) (merge : ∀ S T, P S → P T → P (cup S T)) :
    ∃ U, P U ∧ ∀ T, P T → ∀ y ∈ xs, T y → U y := by
  induction xs with
  | nil =>
    obtain ⟨U,h⟩ := start
    exact ⟨U,h,by simp⟩
  | cons x xs ih =>
    obtain ⟨U,h,b⟩ := ih
    by_cases e : ∃ T, P T ∧ T x
    · obtain ⟨V,v,xv⟩ := e
      refine ⟨cup U V,merge U V h v,?_⟩
      intro T t y mem z
      rcases List.mem_cons.mp mem with a|a
      · exact Or.inr (a.symm ▸ xv)
      · exact Or.inl (b T t y a z)
    exact ⟨U,h,fun T t y m z => (List.mem_cons.mp m).elim
      (fun a => False.elim (e ⟨T,t,a ▸ z⟩)) (fun a => b T t y a z)⟩

private theorem modular (xs : List α) (A B : Mask α) :
    sizeOfMask (cup A B) xs + sizeOfMask (cap A B) xs =
    sizeOfMask A xs + sizeOfMask B xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sizeOfMask,tally,cup,cap] at *
    grind

def down (p : α → α → Prop) (x : α) : Mask α :=
  fun y => ∀ S, ideal p S → S x → S y

private theorem choose (M : Rank α) (p : α → α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs) (x : α) (ts : List α) (a : Nat)
    (fit : ∀ S, ideal p S → sizeOfMask S (x::ts) ≤ M.r S + a) :
    (0 < a ∧ ∀ S, ideal p S → sizeOfMask S ts ≤ M.r S + (a-1)) ∨
    ∃ y, down p x y ∧ M.r (add y (fun _ => False)) = 1 ∧ ∀ S, ideal p S →
      sizeOfMask S ts + 1 ≤ M.r (add y S) + a := by
  let tight (S : Mask α) := ideal p S ∧ ¬S x ∧ sizeOfMask S ts = M.r S + a
  have weak (S : Mask α) (h : ideal p S) : sizeOfMask S ts ≤ M.r S + a := by
    have := fit S h
    simp only [sizeOfMask,tally] at *
    split at this <;> omega
  by_cases t : ∃ S, tight S
  · have merge (S T : Mask α) (s : tight S) (u : tight T) : tight (cup S T) := by
      have c := idealsCup s.1 u.1
      refine ⟨c,fun e => e.elim s.2.1 u.2.1,?_⟩
      have su := s.2.2
      have tu := u.2.2
      have := weak _ c
      have := weak _ (idealsCap s.1 u.1)
      have := modular ts S T
      have sm : M.r (cup S T) + M.r (cap S T) ≤ M.r S + M.r T :=
        Posterior.rankSubmod M xs full S T
      omega
    obtain ⟨U,u,top⟩ := largest tight xs t merge
    have di : ideal p (down p x) := fun i j e dj S h sx => h i j e (dj S h sx)
    have dx : down p x x := fun _ _ sx => sx
    have larger : M.r U < M.r (cup U (down p x)) := by
      have w := fit _ (idealsCup u.1 di)
      have cnt : sizeOfMask U ts ≤ sizeOfMask (cup U (down p x)) ts := by
        clear w top u t fit weak merge
        induction ts with
        | nil => exact Nat.le_refl _
        | cons z zs ih => simp only [sizeOfMask,tally,cup] at *; grind
      have := u.2.2
      simp only [sizeOfMask,tally,show cup U (down p x) x from Or.inr dx,↓reduceIte] at w
      unfold sizeOfMask at cnt this
      omega
    obtain ⟨y,inc,up⟩ := GapComponents.augment M xs full (fun _ => Or.inl) larger
    have dy : down p x y := inc.elim (fun uy => by
      have e : add y U = U := by funext z; simp [add]; grind
      rw [e] at up; omega) id
    have one := Rank.smaller (A := fun _ => False) (fun _ e => e.elim) up
    have z := M.zero
    have := M.step y (fun _ => False)
    refine Or.inr ⟨y,dy,by omega,?_⟩
    intro S h
    have := M.step y S
    have v := weak S h
    by_cases eq : sizeOfMask S ts = M.r S + a
    · have no : ¬S x := by
        intro sx
        have := fit S h
        simp only [sizeOfMask,tally,sx,↓reduceIte] at this eq
        omega
      have j : Sub S U := fun z => top S ⟨h,no,eq⟩ z (full z)
      have := Rank.smaller j up
      omega
    omega
  · have strict (S : Mask α) (h : ideal p S) : sizeOfMask S ts < M.r S + a := by
      have w := fit S h
      by_cases sx : S x
      · simp only [sizeOfMask,tally,sx,↓reduceIte] at w ⊢; omega
      have ne : sizeOfMask S ts ≠ M.r S + a := fun eq => t ⟨S,h,sx,eq⟩
      have := weak S h
      omega
    have pos := strict (fun _ => False) (by unfold ideal; simp)
    rw [M.zero] at pos
    exact Or.inl ⟨by omega,fun S h => by have := strict S h; omega⟩

def after (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (y : α) : Rank α where
  r S := M.r (add y S) - M.r (add y (fun _ => False))
  zero := Nat.sub_self _
  step x S := by
    have h := M.step x (add y S)
    rw [show add y (add x S) = add x (add y S) by funext z; simp [add,or_left_comm]]
    omega
  diminish x A B s := by
    have h := M.diminish x (add y A) (add y B) (fun z e => e.imp_right (s z))
    have low (S : Mask α) : M.r (add y (fun _ => False)) ≤ M.r (add y S) := by
      exact HiddenHierarchy.mono M xs full (fun _ z => z.imp_right (fun e => e.elim))
    have := low A
    have := low B
    have := low (add x A)
    have := low (add x B)
    have eq (S : Mask α) : add y (add x S) = add x (add y S) := by
      funext z; simp [add,or_left_comm]
    rw [← eq,← eq] at h
    omega

def labels (bs : List α) : Mask α := fun x => x ∈ bs

theorem route (M : Rank α) (p : α → α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs) (ts : List α) (a : Nat)
    (fit : ∀ S, ideal p S → sizeOfMask S ts ≤ M.r S + a) :
    ∃ bs : List α, M.r (labels bs) = bs.length ∧
      ∀ S, ideal p S → sizeOfMask S ts ≤ sizeOfMask S bs + a := by
  induction ts generalizing M a with
  | nil =>
    refine ⟨[],?_,fun S _ => Nat.zero_le _⟩
    rw [show labels ([] : List α) = fun _ => False by funext z; simp [labels], M.zero]; rfl
  | cons x ts ih =>
    rcases choose M p xs full x ts a fit with ⟨pos,s⟩ | ⟨y,d,one,s⟩
    · obtain ⟨bs,ind,w⟩ := ih M (a-1) s
      refine ⟨bs,ind,fun S h => ?_⟩
      have := w S h
      simp only [sizeOfMask,tally] at this ⊢
      split <;> omega
    have next (S : Mask α) (h : ideal p S) :
        sizeOfMask S ts ≤ (after M xs full y).r S + a := by
      change _ ≤ M.r (add y S) - M.r (add y (fun _ => False)) + a
      have := s S h
      omega
    obtain ⟨bs,ind,w⟩ := ih (after M xs full y) a next
    refine ⟨y::bs,?_,fun S h => ?_⟩
    · change M.r (add y (labels bs)) - M.r (add y (fun _ => False)) = _ at ind
      have lo := HiddenHierarchy.mono M xs full (A := add y (fun _ => False))
        (B := add y (labels bs)) (fun _ z => z.imp_right (fun e => e.elim))
      rw [show labels (y::bs) = add y (labels bs) by funext z; simp [labels,add],
          List.length_cons]
      omega
    have := w S h
    have := d S h
    simp only [sizeOfMask,tally] at *
    grind

private theorem extendBasis (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (bs : List α) (ind : M.r (labels bs) = bs.length) :
    ∃ B : List α, M.r (labels B) = B.length ∧ B.length = M.r allItems ∧
      ∀ S, sizeOfMask S bs ≤ sizeOfMask S B := by
  suffices gen : ∀ d : Nat, ∀ L : List α, M.r (labels L) = L.length →
      M.r allItems ≤ L.length + d →
      ∃ B : List α, M.r (labels B) = B.length ∧ B.length = M.r allItems ∧
        ∀ S, sizeOfMask S L ≤ sizeOfMask S B from gen _ bs ind (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
    intro L e b
    have := HiddenHierarchy.mono M xs full (A := labels L) (B := allItems) (fun _ _ => trivial)
    exact ⟨L,e,by omega,fun _ => Nat.le_refl _⟩
  | succ d ih =>
    intro L e b
    by_cases lt : M.r (labels L) < M.r allItems
    · obtain ⟨x,_,up⟩ := GapComponents.augment M xs full (fun _ _ => trivial) lt
      have i : M.r (labels (x::L)) = (x::L).length := by
        have := M.step x (labels L)
        rw [show labels (x::L) = add x (labels L) by funext z; simp [labels,add],
            List.length_cons]
        omega
      obtain ⟨B,u,v,w⟩ := ih _ i (by simp only [List.length_cons]; omega)
      refine ⟨B,u,v,fun S => Nat.le_trans ?_ (w S)⟩
      simp only [sizeOfMask,tally]
      split <;> omega
    have := HiddenHierarchy.mono M xs full (A := labels L) (B := allItems) (fun _ _ => trivial)
    exact ⟨L,e,by omega,fun _ => Nat.le_refl _⟩

/-- The signed width of any integral ticket count bounds the simultaneous
prefix deficit of a single basis of the original matroid. -/
theorem basis (M : Rank α) (p : α → α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs) (ts : List α) (a b : Nat)
    (fit : ∀ S, ideal p S → sizeOfMask S ts ≤ M.r S + a ∧ M.r S ≤ sizeOfMask S ts + b) :
    ∃ B : List α, M.r (labels B) = B.length ∧ B.length = M.r allItems ∧
      ∀ S, ideal p S → M.r S ≤ sizeOfMask S B + (a+b) := by
  obtain ⟨bs,i,w⟩ := route M p xs full ts a (fun S h => (fit S h).1)
  obtain ⟨B,u,v,g⟩ := extendBasis M xs full bs i
  refine ⟨B,u,v,fun S h => ?_⟩
  have := (fit S h).2
  have := w S h
  have := g S
  omega

end
end LinearMatroid.IdealTickets

namespace LinearMatroid.IdealTickets
open Classical SwapComponents
variable {α : Type}

/-- Decide which rank witnesses need a second solver by comparing
only their ticket counts with the true ranks. -/
theorem hot (M R N : Rank α) (p : α → α → Prop)
    (xs : List α) (full : ∀ x, x ∈ xs) (H J : List α) (d : Nat)
    (upper : ∀ S, ideal p S → sizeOfMask S H = R.r S)
    (second : ∀ S, ideal p S → sizeOfMask S J = N.r S)
    (sandwich : ∀ S, ideal p S → M.r S ≤ N.r S ∧ N.r S ≤ R.r S)
    (correct : ∀ S, ideal p S → M.r S + d < sizeOfMask S H → N.r S ≤ M.r S + d) :
    ∃ B : List α, M.r (labels B) = B.length ∧ B.length = M.r allItems ∧
      ∀ S, ideal p S → M.r S ≤ sizeOfMask S B + d := by
  apply basis M p xs full J d 0
  intro S h
  have := upper S h
  have := second S h
  have := sandwich S h
  have := correct S h
  omega

/-- A witness F attaining the rank bound for a set S must be hot
when S has excessive predicted count. -/
theorem witness (S F : Mask α) (H : List α) (rS rF outside d : Nat)
    (rank : rS = rF + outside)
    (bound : sizeOfMask (fun x => S x ∧ ¬F x) H ≤ outside)
    (deep : rS + d < sizeOfMask S H) : rF + d < sizeOfMask F H := by
  have cnt (L : List α) : sizeOfMask S L ≤
      sizeOfMask F L + sizeOfMask (fun x => S x ∧ ¬F x) L := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      simp only [sizeOfMask,tally] at *
      grind
  have := cnt H
  omega

end LinearMatroid.IdealTickets
