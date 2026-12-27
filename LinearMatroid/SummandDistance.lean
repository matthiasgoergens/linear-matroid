import LinearMatroid.Posterior

/-! A bounded oscillation of rank difference preserves all but twice
that many direct summands in a common minor. -/
namespace LinearMatroid.SummandDistance
open Classical
variable {α ι : Type} (f : α → ι) (e : Mask α → Int)

def onList (f : α → ι) (s : List ι) : Mask α := fun x => f x ∈ s
def patch (f : α → ι) (i : ι) (X : Mask α) := ∀ x, X x → f x = i
def cup (X Y : Mask α) : Mask α := fun x => X x ∨ Y x
def away (f : α → ι) (A : Mask α) (i : ι) := ∀ x, A x → f x ≠ i

def falling := ∀ i X A B, patch f i X → Sub A B → away f B i →
  e (cup B X) - e B ≤ e (cup A X) - e A

theorem raiseAll (fall : falling f e) (s : List ι) (nd : s.Nodup) :
    ∃ (k : List ι) (C : Mask α), k.Sublist s ∧ Sub C (onList f s) ∧
      (∀ i ∈ k, away f C i ∧ ∀ X, patch f i X → e (cup C X) ≤ e C) ∧
      (s.length : Int) + e (fun _ => False) ≤ k.length + e C := by
  induction s with
  | nil => exact ⟨[],fun _ => False,.slnil,fun _ h => h.elim,by simp,by simp⟩
  | cons i s ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨k,C,ks,cs,safe,bill⟩ := ih nd
    have ci : away f C i := by
      unfold Sub onList at cs
      unfold away
      grind
    by_cases a : ∀ X, patch f i X → e (cup C X) ≤ e C
    · refine ⟨i::k,C,ks.cons_cons i,fun x h => List.mem_cons_of_mem _ (cs x h),?_,?_⟩
      · intro j hj; rcases List.mem_cons.mp hj with rfl|h; exact ⟨ci,a⟩; exact safe j h
      · simp only [List.length_cons]; omega
    obtain ⟨X,p,inc⟩ : ∃ X, patch f i X ∧ e C < e (cup C X) := by
      exact byContradiction fun no => a fun X p => Int.le_of_not_gt fun h => no ⟨X,p,h⟩
    refine ⟨k,cup C X,ks.cons i,?_,?_,?_⟩
    · unfold Sub onList at *
      unfold patch at p
      unfold cup
      grind
    · intro j hj
      obtain ⟨cj,b⟩ := safe j hj
      have js := ks.subset hj
      have aj : away f (cup C X) j := by
        unfold patch at p
        unfold away cup at *
        grind
      refine ⟨aj,fun Y py => ?_⟩
      have := fall j Y C (cup C X) py (fun _ h => Or.inl h) aj
      have := b Y py
      omega
    · simp only [List.length_cons]; omega

theorem lowerAll (fall : falling f e) (C : Mask α) (k : List ι) (nd : k.Nodup)
    (safe : ∀ i ∈ k, away f C i ∧ ∀ X, patch f i X → e (cup C X) ≤ e C) :
    ∃ (r : List ι) (Y : Mask α), r.Sublist k ∧
      Sub (cup C (onList f r)) Y ∧ Sub Y (cup C (onList f k)) ∧
      (∀ A, Sub C A → Sub A (cup C (onList f r)) → e A = e C) ∧
      (k.length : Int) + e Y ≤ r.length + e C := by
  induction k with
  | nil =>
    refine ⟨[],C,.slnil,?_,fun _ h => Or.inl h,?_,by simp⟩
    · simp [Sub,cup,onList]
    · intro A ca ac
      have : A = C := by
        funext x
        simp [Sub,cup,onList] at ac
        exact propext ⟨ac x,ca x⟩
      rw [this]
  | cons i k ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ci,top⟩ := safe i (by simp)
    obtain ⟨r,Y,rk,lo,hi,flat,bill⟩ := ih nd (fun j h => safe j (by simp [h]))
    have yi : away f Y i := by
      unfold Sub cup onList at hi
      unfold away at *
      grind
    by_cases ok : ∀ X, patch f i X → e Y ≤ e (cup Y X)
    · let I : Mask α := fun x => f x = i
      have same : e (cup Y I) = e Y := by
        have cy : Sub C Y := fun _ h => lo _ (Or.inl h)
        have p : patch f i I := fun _ h => h
        have := fall i I C Y p cy yi
        have := top I p
        have := ok I p
        omega
      refine ⟨i::r,cup Y I,rk.cons_cons i,?_,?_,?_,?_⟩
      · simp only [Sub,cup,onList,I,List.mem_cons] at lo ⊢
        grind
      · simp only [Sub,cup,onList,I,List.mem_cons] at hi ⊢
        grind
      · intro A ca ac
        let B : Mask α := fun x => A x ∧ f x ≠ i
        let X : Mask α := fun x => A x ∧ f x = i
        have p : patch f i X := fun _ h => h.2
        have cb : Sub C B := fun x h => ⟨ca x h,ci x h⟩
        have br : Sub B (cup C (onList f r)) := by
          simp only [Sub,cup,onList,B,List.mem_cons] at ac ⊢
          grind
        have by' : Sub B Y := fun x h => lo x (br x h)
        have eq : A = cup B X := by funext x; simp only [B,X,cup]; grind
        have := flat B cb br
        have := fall i X B Y p by' yi
        have := fall i X C B p cb (fun x h => h.2)
        have := top X p
        have := ok X p
        rw [eq]
        omega
      · simp only [List.length_cons]; omega
    obtain ⟨X,p,dec⟩ : ∃ X, patch f i X ∧ e (cup Y X) < e Y := by
      exact byContradiction fun no => ok fun X p => Int.le_of_not_gt fun h => no ⟨X,p,h⟩
    refine ⟨r,cup Y X,rk.cons i,fun x h => Or.inl (lo x h),?_,flat,?_⟩
    · simp only [Sub,cup,onList,patch,List.mem_cons] at hi p ⊢
      grind
    · simp only [List.length_cons]; omega

/-- M is a direct sum by colour. N differs by an error of oscillation d.
Contract C in N, then restrict to the retained colours. Every rank agrees. -/
theorem recover (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (s : List ι) (nd : s.Nodup)
    (direct : ∀ i X A, patch f i X → away f A i →
      M.r (cup A X) = M.r A + M.r X)
    (d : Nat) (osc : ∀ A B, N.r A + M.r B ≤ M.r A + N.r B + d) :
    ∃ (r : List ι) (C : Mask α), r.Sublist s ∧ s.length ≤ r.length + 2*d ∧
      Sub C (onList f s) ∧ (∀ i ∈ r, away f C i) ∧
      ∀ X, Sub X (onList f r) → N.r (cup C X) = N.r C + M.r X := by
  let g (A : Mask α) : Int := (N.r A : Int) - M.r A
  have fall : falling f g := by
    intro i X A B p ab bi
    have := direct i X A p (fun x h => bi x (ab x h))
    have := direct i X B p bi
    have h : N.r (cup B X) + N.r A ≤ N.r (cup A X) + N.r B :=
      Freeze.dr N xs full ab X
    unfold g
    omega
  obtain ⟨k,C,ks,cs,safe,b⟩ := raiseAll f g fall s nd
  obtain ⟨r,Y,rk,_,_,flat,c⟩ := lowerAll f g fall C k (nd.sublist ks) safe
  have dis : ∀ i ∈ r, away f C i := fun i h => (safe i (rk.subset h)).1
  refine ⟨r,C,rk.trans ks,?_,cs,dis,?_⟩
  · have := osc C Y
    have := osc C (fun _ => False)
    unfold g at b c
    omega
  intro X sub
  have u := flat (cup C X) (fun _ h => Or.inl h) (fun x h => Or.imp id (sub x) h)
  have sep : ∀ t : List ι, (∀ i ∈ t, away f C i) →
      ∀ Z, Sub Z (onList f t) → M.r (cup C Z) = M.r C + M.r Z := by
    intro t
    induction t with
    | nil =>
      intro _ Z z
      have h : Z = (fun _ => False) := by
        funext x
        simp [Sub,onList] at z
        simp [z x]
      rw [h,M.zero]
      rw [show cup C (fun _ => False) = C by funext x; simp [cup],Nat.add_zero]
    | cons i t ih =>
      intro a Z z
      let D : Mask α := fun x => Z x ∧ f x ≠ i
      let U : Mask α := fun x => Z x ∧ f x = i
      have dt : Sub D (onList f t) := by
        simp only [Sub,onList,D,List.mem_cons] at z ⊢
        grind
      have di : away f D i := fun x h => h.2
      have p : patch f i U := fun x h => h.2
      have eq : Z = cup D U := by funext x; simp only [cup,D,U]; grind
      have assoc : cup C (cup D U) = cup (cup C D) U := by funext x; simp [cup,or_assoc]
      have ai : away f (cup C D) i := fun x h => h.elim (a i (by simp) x) (di x)
      rw [eq,assoc,direct i U _ p ai,direct i U _ p di,
        ih (fun j h => a j (by simp [h])) D dt,Nat.add_assoc]
  have := sep r dis X sub
  unfold g at u
  omega

end LinearMatroid.SummandDistance
