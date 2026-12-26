import LinearMatroid.ScanCredit

/-! Process the nested tests backwards. After seeing each timed path
one may reserve any vertex on it for the rest of the construction. -/
namespace LinearMatroid.TimedPaths
open Freeze ScanCredit
variable {α : Type} (M : Rank α) (D : Mask α) (L : α → Mask α)

inductive Walk : α → α → Mask α → Prop
  | stop {x} (last : ¬ D x) : Walk x x (fun z => z = x)
  | step {x z y V} (src : D x) (edge : L x z) (tail : Walk z y V) :
      Walk x y (add x V)

theorem ends {x y V} (h : Walk D L x y V) : V x ∧ V y ∧ ¬ D y := by
  induction h with
  | stop last => exact ⟨rfl,rfl,last⟩
  | step _ _ _ ih => exact ⟨.inl rfl,.inr ih.2.1,ih.2.2⟩

variable (xs : List α) (full : ∀ a, a ∈ xs)
include xs full

theorem descend (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    (T : Mask α) (x : α) (inc : M.r T < M.r (add x T)) :
    ∃ y V, Walk D L x y V ∧ ∀ z, V z → M.r T < M.r (add z T) := by
  suffices ∀ n a, q a < n → M.r T < M.r (add a T) →
      ∃ y V, Walk D L a y V ∧ ∀ z, V z → M.r T < M.r (add z T) from
    this _ x (Nat.lt_succ_self _) inc
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a lt h
    by_cases da : D a
    · have out : ∃ z, L a z ∧ M.r T < M.r (add z T) := by
        apply Classical.byContradiction
        intro no
        have flat := TwoHop.absorb M xs full T (L a) fun z hz =>
          Nat.le_of_not_gt fun hz' => no ⟨z,hz,hz'⟩
        have up := HiddenHierarchy.mono M xs full (A := add a T) (B := add a (join T (L a)))
          (fun _ e => e.imp_right Or.inl)
        exact Nat.not_lt_of_ge (loss a da) (Rank.smaller (B := join T (L a))
          (fun _ => Or.inr) (by omega))
      obtain ⟨z,lz,hz⟩ := out
      have := early a da z lz
      obtain ⟨y,V,path,hy⟩ := ih z (by omega) hz
      exact ⟨y,_,.step da lz path,fun b hb => hb.elim (fun e => e.symm ▸ h) (hy b)⟩
    exact ⟨a,_,.stop da,fun _ e => e.symm ▸ h⟩

/-- The choice function sees the current path and the already booked set. -/
inductive Book (pick : α → α → Mask α → Mask α → α) :
    List (Mask α × α) → Mask α → Prop
  | nil : Book pick [] (fun _ => False)
  | cons {T x l R y V}
      (tail : Book pick l R) (path : Walk D L x y V)
      (free : ∀ z, V z → ¬join T R z)
      (live : ∀ z, V z → M.r (join T R) < M.r (add z (join T R))) :
      Book pick ((T,x)::l) (add (pick x y V R) R)

theorem reserve (q : α → Nat)
    (loss : ∀ a, D a → M.r (add a (L a)) ≤ M.r (L a))
    (early : ∀ a, D a → ∀ z, L a z → q z < q a)
    (pick : α → α → Mask α → Mask α → α)
    (sel : ∀ x y V R, Walk D L x y V → V (pick x y V R))
    {S l} (h : Chain S l)
    (live : ∀ a ∈ l, M.r a.1 < M.r (add a.2 a.1)) :
    ∃ R, Book M D L pick l R ∧
      ∀ U, Sub U S → M.r (join U R) = M.r U + l.length := by
  induction h with
  | nil =>
    refine ⟨_,.nil,fun U _ => ?_⟩
    rw [show join U (fun _ => False) = U by funext z; simp [join]]; rfl
  | @cons S T l x st _ ih =>
    obtain ⟨R,b,eq⟩ := ih (fun a ha => live a (by simp [ha]))
    have inc : M.r (join T R) < M.r (add x (join T R)) := by
      rw [← show join (add x T) R = add x (join T R) by funext a; simp [add,join,or_assoc],
        eq _ (fun _ a => a), eq T (fun _ => Or.inr)]
      exact Nat.add_lt_add_right (live (T,x) (by simp)) _
    obtain ⟨y,V,path,op⟩ := descend M D L xs full q loss early _ _ inc
    have free (z) (hz : V z) (mem : join T R z) : False := by
      have e := op z hz
      rw [show add z (join T R) = join T R by funext a; simp only [add]; grind] at e
      omega
    refine ⟨_,.cons b path free op,?_⟩
    intro U us
    have ut : Sub U T := fun a e => st a (us a e)
    let v := pick x y V R
    have lift : M.r (join U R) < M.r (add v (join U R)) :=
      Rank.smaller (fun z e => e.imp_left (ut z)) (op v (sel x y V R path))
    have := M.step v (join U R)
    have := eq U (fun a e => Or.inr (ut a e))
    rw [show join U (add (pick x y V R) R) = add v (join U R) by
      funext a; simp only [add,join,v]; grind, List.length_cons]
    omega

omit xs full in
/-- A first step still forbidden at x has an owner in the same component.
Component numbers increase along every arc between components. -/
theorem internal (W : Mask α) (F : α → Mask α) (part pos : α → Nat)
    (arcs : ∀ j x, W j → W x → (F j x ∨ ∃ z, L x z ∧ add j (F j) z) →
      part j ≤ part x)
    (ordered : ∀ x j, W x → W j → pos x ≤ pos j → part x ≤ part j)
    {x z : α} (wx : W x) (edge : L x z)
    (blocked : ∃ j, W j ∧ pos x ≤ pos j ∧ add j (F j) z) :
    ∃ j, W j ∧ part j = part x ∧ add j (F j) z := by
  obtain ⟨j,wj,le,h⟩ := blocked
  exact ⟨j,wj,Nat.le_antisymm (arcs j x wj wx (.inr ⟨z,edge,h⟩))
    (ordered x j wx wj le),h⟩

omit xs full in
theorem singleton (W : Mask α) (F : α → Mask α) (part : α → Nat)
    (arcs : ∀ j x, W j → W x → (F j x ∨ ∃ z, L x z ∧ add j (F j) z) →
      part j ≤ part x)
    {x z : α} (wx : W x) (edge : L x z) (ne : z ≠ x)
    (alone : ∀ j, W j → part j = part x → j = x)
    (owner : ∃ j, W j ∧ part j = part x ∧ add j (F j) z) :
    F x z ∧ ¬W z := by
  obtain ⟨j,wj,eq,h⟩ := owner
  have := alone j wj eq
  subst j
  have f := h.resolve_left ne
  exact ⟨f,fun wz => ne (alone z wz (Nat.le_antisymm
    (arcs z x wz wx (.inr ⟨z,edge,.inl rfl⟩)) (arcs x z wx wz (.inl f))))⟩

end LinearMatroid.TimedPaths
