import LinearMatroid.SealForest

/-! Split a graph of true inequalities at public interval deadlines. -/
namespace LinearMatroid.Expiry
open SealForest
variable {α : Type}

theorem least (u : α → Nat) (a : α) (xs : List α) :
    ∃ z ∈ a::xs, ∀ x ∈ a::xs, u z ≤ u x := by
  induction xs generalizing a with
  | nil => exact ⟨a, by simp, by simp⟩
  | cons b xs ih =>
    obtain ⟨z,h,m⟩ := ih b
    by_cases e : u a ≤ u z
    · exact ⟨a,by simp,fun x hx => (List.mem_cons.mp hx).elim
        (by rintro rfl; exact Nat.le_refl _) (fun q => Nat.le_trans e (m x q))⟩
    · exact ⟨z,List.mem_cons_of_mem _ h,fun x hx => (List.mem_cons.mp hx).elim
        (by rintro rfl; omega) (m x)⟩

theorem transport {F : List (α × α)} {x y : α} (r : Reach F x y)
    (P : α → Prop) (ends : ∀ e ∈ F, P e.1 ∧ P e.2) (h : P x) : P y := by
  suffices P x ↔ P y from this.mp h
  clear h
  induction r with
  | refl => rfl
  | edge m => exact iff_of_true (ends _ m).1 (ends _ m).2
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- Every vertex reaches a pin of its date. Across distinct dates
the earlier date strictly separates the two true slots. -/
theorem sweep (p u : α → Nat) (V : List α) (E : List (α × α))
    (valid : ∀ x ∈ V, p x ≤ u x)
    (forward : ∀ e ∈ E, p e.1 ≤ p e.2) :
    ∃ (d : α → Nat) (F : List (α × α)), F ⊆ E ∧
      (∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V ∧ d e.1 = d e.2) ∧
      (∀ x ∈ V, p x ≤ d x ∧ d x ≤ u x ∧ ∃ z ∈ V, Reach F x z ∧ u z = d x) ∧
      (∀ e ∈ E, e.1 ∈ V → e.2 ∈ V → d e.1 = d e.2 ∨ d e.1 < p e.2) := by
  classical
  induction V using WellFounded.induction (measure (fun l : List α => l.length)).wf with
  | _ V ih =>
    cases V with
    | nil => exact ⟨u,[],by simp⟩
    | cons a xs =>
      let L := a::xs
      obtain ⟨z,hz,first⟩ := least u a xs
      let P := fun x => x ∈ L ∧ p x ≤ u z
      let G := E.filter fun e => decide (P e.1 ∧ P e.2)
      have ends : ∀ e ∈ G, P e.1 ∧ P e.2 := by simp [G]
      let C := Reach G z
      have root : C z := .refl _
      have early : ∀ x, C x → P x :=
        fun x h => transport h P ends ⟨hz, valid z hz⟩
      let R := L.filter fun x => decide (¬ C x)
      have rem : ∀ x, x ∈ R ↔ x ∈ L ∧ ¬ C x := by simp [R]
      have lt : R.length < L.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨z,hz,by simp [root]⟩
      obtain ⟨d,F,sub,int,box,cross⟩ := ih R lt
        (fun x h => valid x ((rem x).mp h).1)
      let D := fun x => if C x then u z else d x
      let A := G.filter fun e => decide (C e.1)
      have link : ∀ e ∈ G, C e.1 ↔ C e.2 := fun e h =>
        ⟨fun r => .trans r (.edge h), fun r => .trans r (.symm (.edge h))⟩
      have lift : ∀ x y, Reach G x y → C x → Reach (A ++ F) x y := by
        intro x y h
        suffices (C x → Reach (A ++ F) x y) ∧ (C x ↔ C y) from this.1
        induction h with
        | refl => exact ⟨fun _ => .refl _, Iff.rfl⟩
        | edge h =>
          exact ⟨fun c => .edge (List.mem_append_left _
            (List.mem_filter.mpr ⟨h,decide_eq_true c⟩)),link _ h⟩
        | symm _ i => exact ⟨fun c => .symm (i.1 (i.2.mpr c)),i.2.symm⟩
        | trans _ _ i j => exact ⟨fun c => .trans (i.1 c) (j.1 (i.2.mp c)),i.2.trans j.2⟩
      refine ⟨D,A ++ F,?_,?_,?_,?_⟩
      · intro e h
        rcases List.mem_append.mp h with h|h
        · exact (List.mem_filter.mp (List.mem_filter.mp h).1).1
        · exact sub h
      · intro e h
        rcases List.mem_append.mp h with h|h
        · obtain ⟨g,c⟩ := List.mem_filter.mp h
          have x : C e.1 := of_decide_eq_true c
          exact ⟨(ends e g).1.1,(ends e g).2.1,by simp [D,x,(link e g).mp x]⟩
        · obtain ⟨x,y,eq⟩ := int e h
          obtain ⟨x,nx⟩ := (rem _).mp x
          obtain ⟨y,ny⟩ := (rem _).mp y
          exact ⟨x,y,by simp [D,nx,ny,eq]⟩
      · intro x hx
        by_cases c : C x
        · simp only [D,c]
          exact ⟨(early x c).2,first x hx,z,hz,(lift z x c root).symm,rfl⟩
        · simp only [D,c]
          obtain ⟨b,k,w,m,r,e⟩ := box x ((rem x).mpr ⟨hx,c⟩)
          exact ⟨b,k,w,((rem w).mp m).1,r.mono (fun _ h => List.mem_append_right _ h),e⟩
      · intro e h x y
        have adj : p e.2 ≤ u z → (C e.1 ↔ C e.2) := fun t =>
          link e (List.mem_filter.mpr ⟨h,decide_eq_true
            (show P e.1 ∧ P e.2 from ⟨⟨x,Nat.le_trans (forward e h) t⟩,y,t⟩)⟩)
        by_cases j : C e.2
        · exact .inl (by simp [D,j,(adj (early _ j).2).mpr j])
        by_cases i : C e.1
        · have : u z < p e.2 := Nat.lt_of_not_ge (fun t => j ((adj t).mp i))
          exact .inr (by simpa [D,i])
        simpa [D,i,j] using
          cross e h ((rem _).mpr ⟨x,i⟩) ((rem _).mpr ⟨y,j⟩)


theorem thin (F : List (α × α)) :
    ∃ T ⊆ F, Acyclic T ∧ ∀ x y, Reach F x y → Reach T x y := by
  classical
  induction F with
  | nil => exact ⟨[],List.Subset.refl _,trivial,fun _ _ h => h⟩
  | cons e es ih =>
    obtain ⟨T,s,a,h⟩ := ih
    by_cases m : Reach T e.1 e.2
    · refine ⟨T,fun _ i => List.mem_cons_of_mem _ (s i),a,?_⟩
      intro x y r
      induction r with
      | refl => exact .refl _
      | edge i =>
        rcases List.mem_cons.mp i with rfl|i
        · exact m
        · exact h _ _ (.edge i)
      | symm _ j => exact .symm j
      | trans _ _ j k => exact .trans j k
    · refine ⟨e::T,List.cons_subset_cons _ s,⟨m,a⟩,?_⟩
      intro x y r
      rw [reach_cons_iff] at r ⊢
      exact r.imp (h x y) (Or.imp (And.imp (h _ _) (h _ _)) (And.imp (h _ _) (h _ _)))

/-- Two feasible price plans with the same endpoint counts agree.
Use a pin from the second plan to bound the first date. -/
theorem compare_dates (V : List α) (u d f : α → Nat) (E F : List (α × α))
    (internal : ∀ e ∈ E, d e.1 = d e.2)
    (ordered : ∀ e ∈ F, d e.1 ≤ d e.2)
    (left : (F.map Prod.fst).Perm (E.map Prod.fst))
    (right : (F.map Prod.snd).Perm (E.map Prod.snd))
    (bound : ∀ x ∈ V, d x ≤ u x)
    (pins : ∀ x ∈ V, ∃ z ∈ V, Reach F x z ∧ u z = f x) :
    ∀ x ∈ V, d x ≤ f x := by
  have i := Seal.noCross d E F internal ordered left right
  intro x hx
  obtain ⟨z,h,r,eq⟩ := pins x hx
  rw [reach_internal d i r, ← eq]
  exact bound z h

/-- The hidden witness has at most one edge per label and works
for every directed graph with weakly increasing slot numbers. -/
theorem certificate [DecidableEq α] (p u : α → Nat) (V : List α) (nd : V.Nodup)
    (E : List (α × α)) (valid : ∀ x ∈ V, p x ≤ u x)
    (forward : ∀ e ∈ E, p e.1 ≤ p e.2) :
    ∃ (d : α → Nat) (T : List (α × α)), T ⊆ E ∧ T.length ≤ V.length ∧
      (∀ e ∈ T, e.1 ∈ V ∧ e.2 ∈ V ∧ d e.1 = d e.2) ∧
      (∀ x ∈ V, p x ≤ d x ∧ d x ≤ u x ∧ ∃ z ∈ V, Reach T x z ∧ u z = d x) ∧
      (∀ e ∈ E, e.1 ∈ V → e.2 ∈ V → d e.1 = d e.2 ∨ d e.1 < p e.2) := by
  obtain ⟨d,F,s,i,b,c⟩ := sweep p u V E valid forward
  obtain ⟨T,h,a,m⟩ := thin F
  obtain ⟨_,_,_,_,count⟩ := exists_rep V nd T
    (fun e j => ⟨(i e (h j)).1,(i e (h j)).2.1⟩) a
  refine ⟨d,T,fun _ j => s (h j),by omega,fun e j => i e (h j),?_,c⟩
  intro x hx
  obtain ⟨k,l,z,hz,r,eq⟩ := b x hx
  exact ⟨k,l,z,hz,m _ _ r,eq⟩

end LinearMatroid.Expiry
