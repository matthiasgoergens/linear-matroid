import LinearMatroid.BranchBarrier

/-! Boundary labels may occur in arbitrarily many projections. Only
their assigned outputs need to be charged. -/
namespace LinearMatroid.BranchBarrier
open Classical Tree
noncomputable section
variable {α : Type} (L : Mask α) (C : α → Mask α) (I X : Mask α)

/-- I is the set of interior row labels, X the deeper core. -/
def enclosed := ∀ y, X y → ¬ I y →
    ¬ L y ∧ C y y ∧ ∀ z, C y z → z = y ∨ I z

theorem coreSpan (f : enclosed L C I X) (t : Tree α)
    (ok : checks L C t) : rank t X ≤ num I t := by
  have aux (xs : List α) :
      rank t (fun x => I x ∨ (X x ∧ x ∈ xs)) ≤ rank t I := by
    induction xs with
    | nil => simp
    | cons y ys ih =>
      let Y : Mask α := fun x => I x ∨ (X x ∧ x ∈ y::ys)
      by_cases h : X y ∧ ¬ I y
      · obtain ⟨hy,self,other⟩ := f y h.1 h.2
        have sub : Sub (C y) Y := by
          intro z hz
          rcases other z hz with rfl | e
          · exact .inr ⟨h.1,by simp⟩
          · exact .inl e
        have := diminish t (C y) Y sub y self
        have := ok y hy y self
        have a : rank t (dropOne Y y) ≤ rank t (fun x => I x ∨ (X x ∧ x ∈ ys)) := by
          apply mono
          intro x _ e
          simpa [Y,List.mem_cons,e.2] using e.1
        change rank t Y ≤ _
        omega
      · refine Nat.le_trans (mono t ?_) ih
        intro x _ e
        rcases e with a | ⟨b,m⟩
        · exact .inl a
        rcases List.mem_cons.mp m with rfl | u
        · exact .inl (Classical.byContradiction fun n => h ⟨b,n⟩)
        · exact .inr ⟨b,u⟩
  exact Nat.le_trans (mono t (fun x m hx => Or.inr ⟨hx,m⟩))
    (Nat.le_trans (aux (labels t)) (bound t I))

/-- For each private column y, any second circuit label z in the block
must either be y or its cross-packet mate. Both are billed to y. -/
def witnesses (bill : α → α) (d : Nat) :=
  ∀ t : Tree α, (labels t).Nodup → num I t ≤ d*d →
    ∃ ys : List α, ys.Nodup ∧ d * num I t ≤ 3 * ys.length ∧
      ∀ y ∈ ys, ¬ L y ∧ ∃ x ∈ labels t, C y x ∧
        ∀ z ∈ labels t, C y z → z ≠ x → bill z = y

variable {bill : α → α} {d : Nat}

theorem coreBlock (f : enclosed L C I X) (ex : witnesses L C I bill d)
    (t : Tree α) (nd : (labels t).Nodup) (alive : live t)
    (ok : checks L C t) (cap : rank t full ≤ 2*d+1) :
    d * rank t X ≤ 3 * (labels t).length := by
  by_cases h : num I t ≤ d*d
  · have z : rank t (fun _ => False) = 0 := absent t (fun _ _ => id)
    have s := flat L C t ok (fun _ => False) (fun x m _ => by
      have a := alive x m
      have b : rank t (lone x) ≤ rank t (add x (fun _ => False)) :=
        mono t (fun _ _ e => .inl e)
      omega)
    simp only [not_false_eq_true,and_true] at s
    obtain ⟨ys,distinct,size,w⟩ := ex t nd h
    have sub : ys ⊆ (labels t).map bill := by
      intro y hy
      obtain ⟨ny,x,m,c,b⟩ := w y hy
      obtain ⟨u,cu,mu,ne⟩ := s y ny x c m
      exact List.mem_map.mpr ⟨u,mu,b u mu cu ne⟩
    have a := distinct.length_le_of_subset sub
    rw [List.length_map] at a
    have := Nat.mul_le_mul_left d (coreSpan L C I X f t ok)
    omega
  · have u : rank t X ≤ rank t full := mono t (fun _ _ _ => trivial)
    have v := Nat.mul_le_mul_left d (Nat.le_trans u cap)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm d 2 d] at v
    have a : num I t ≤ (labels t).length := List.length_filter_le _ _
    have : d ≤ d*d := by
      cases d with
      | zero => simp
      | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem intervalBarrier (f : enclosed L C I X) (ex : witnesses L C I bill d)
    (t : Tree α) (nd : (labels t).Nodup) (alive : live t)
    (small : ∀ y, ¬ L y → num (C y) t ≤ 2*d+1+1) (ok : checks L C t) :
    d * rank t X ≤ 3 * (labels t).length := by
  induction t with
  | leaf x => exact coreBlock L C I X f ex _ nd alive ok (by simp [rank,full])
  | join q l r a b =>
    by_cases h : 2*d+1 < q
    · obtain ⟨al,ar⟩ := childLive alive nd
      obtain ⟨cl,cr⟩ := children L C h small ok
      simp only [labels] at nd
      obtain ⟨dl,dr,_⟩ := List.nodup_append.mp nd
      simp only [num,labels,List.filter_append,List.length_append] at small
      have hl := a dl al (fun y hy => by have := small y hy; unfold num; omega) cl
      have hr := b dr ar (fun y hy => by have := small y hy; unfold num; omega) cr
      have u : rank (join q l r) X ≤ rank l X + rank r X := Nat.min_le_right _ _
      have m := Nat.mul_le_mul_left d u
      rw [Nat.mul_add] at m
      simp only [labels,List.length_append]
      omega
    · exact coreBlock L C I X f ex _ nd alive ok (by simp only [rank]; omega)

end
end LinearMatroid.BranchBarrier
