import LinearMatroid.DefectRoutes
import LinearMatroid.ThinnedSquare

/-! Mixed sampling. For a fixed completed answer A, feasibility of a sample
is given by vertex exclusions and pair exclusions. Expensive labels first. -/
namespace LinearMatroid.SampleFibre
open LocalOrder HiddenFrame Classical
noncomputable section
variable {α : Type}

def without (A : Mask α) (y : α) : Mask α := fun z => A z ∧ z ≠ y

theorem strip (M : Rank α) (A P : Mask α) (x : α) (sub : Sub P A)
    (span : Sp M A x)
    (ok : ∀ y, A y → ¬ P y → ¬ Sp M (without A y) y ∧ Sp M (without A y) x)
    (l : List α) (cover : ∀ y, A y → ¬ P y → y ∈ l) : Sp M P x := by
  induction l generalizing P with
  | nil =>
    exact HiddenFrame.up span (fun y hy => by specialize cover y hy; simp at cover; exact cover)
  | cons b t ih =>
    by_cases h : A b ∧ ¬ P b
    · have u := ok b h.1 h.2
      apply forget M (without A b) P x b _ u.1 u.2
      · exact ih (add b P) (by unfold Sub add at *; grind)
          (by unfold add; grind) (by unfold add; grind)
      · unfold Sub without at *
        grind
    · exact ih P sub ok (by grind)

theorem essential (M : Rank α) (C W : Mask α) (xs : List α)
    (win : ∀ x t, (∃ a, xs = a ++ x::t) → W x → pick M C W x t)
    (y : α) (mem : y ∈ xs) (wy : W y) :
    ¬ Sp M (without (pool C W xs) y) y := by
  let f := fun x => decide (W x)
  have eq (l : List α) : PairTower.put C (l.filter f) = pool C W l := by
    induction l with
    | nil => funext z; simp [PairTower.put,pool,seen]
    | cons x t ih =>
      funext z
      by_cases h : W x <;>
        simp [List.filter,f,h,PairTower.put,show PairTower.put C
          (t.filter fun x => decide (W x)) = pool C W t from ih,add,pool,seen] <;> grind
  have rise : DefectRoutes.rises M C (xs.filter f) := by
    clear mem
    induction xs with
    | nil => trivial
    | cons x t ih =>
      have tail := ih (fun z u ⟨a,e⟩ => win z u ⟨x::a,by simp [e]⟩)
      rw [List.filter]
      split
      · rw [DefectRoutes.rises,eq]
        exact ⟨(win x t ⟨[],rfl⟩ (by unfold f at *; simp_all)).2,tail⟩
      · exact tail
  have h := DefectRoutes.removeOne M C _ rise y (List.mem_filter.mpr ⟨mem,by simp [f,wy]⟩)
  rw [eq] at h
  exact Nat.not_le.mpr h

/-- C is the part of the completed answer fixed by contraction.
For each sampled nonmember, the only pair tests are against more
expensive sampled members, exactly those outside the cheaper pool. -/
theorem fibre (M : Rank α) (A S : Mask α) (xs : List α)
    (full : ∀ x, x ∈ xs) (nd : xs.Nodup) :
    let C : Mask α := fun x => A x ∧ ¬ S x
    let W : Mask α := fun x => A x ∧ S x
    (∀ x t, (∃ a, xs = a ++ x::t) → (pick M C S x t ↔ W x)) ↔
      (∀ y, W y → ¬ Sp M (without A y) y) ∧
      (∀ x t, (∃ a, xs = a ++ x::t) → S x → ¬ A x →
        Sp M A x ∧ ∀ y, W y → y ∉ t → Sp M (without A y) x) := by
  intro C W
  have fresh (x : α) (t : List α) (pos : ∃ a, xs = a ++ x::t) : x ∉ t := by
    obtain ⟨a,e⟩ := pos
    rw [e] at nd
    exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have sub : Sub W S := fun _ h => h.2
  constructor
  · intro ans
    have keep := ThinnedSquare.dropLosers M C S W xs sub (fun x t p => (ans x t p).mp)
    constructor
    · intro y hy
      have h := essential M C W xs (fun x t p h => (keep x t p).mp ((ans x t p).mpr h))
        y (full y) hy
      rwa [show pool C W xs = A by funext z; simp [pool,C,W,seen,full]; grind] at h
    · intro x t p sx ax
      have e := ThinnedSquare.dropLosers M C S (add x W) xs
        (by unfold Sub add; grind) (fun z u q h => Or.inr ((ans z u q).mp h)) x t p
      have nt := fresh x t p
      have sp : Sp M (pool C W t) x := by
        apply Nat.le_of_not_gt
        intro gain
        have eq : pool C (add x W) t = pool C W t := by funext z; simp [pool,seen,add]; grind
        exact ax ((ans x t p).mp (e.mpr ⟨Or.inl rfl,by rwa [eq]⟩)).1
      exact ⟨HiddenFrame.up sp (by unfold Sub pool seen C W; grind),
        fun y hy ny => HiddenFrame.up sp (by unfold Sub pool seen without C W at *; grind)⟩
  · rintro ⟨col,los⟩
    have inc (x : α) (t : List α) (p : ∃ a, xs = a ++ x::t) (h : pick M C S x t) : W x := by
      refine ⟨?_,h.1⟩
      apply Classical.byContradiction
      intro ax
      have u := los x t p h.1 ax
      have s := strip M A (pool C W t) x (by unfold Sub pool seen C W; grind) u.1
        (fun y ay py => by
          have wy : W y := by unfold pool seen C W at *; grind
          exact ⟨col y wy,u.2 y wy (fun m => py (.inr ⟨m,wy⟩))⟩)
        xs (fun z _ _ => full z)
      exact Nat.not_le.mpr h.2 (HiddenFrame.up s
        (fun z a => Or.imp_right (fun v => ⟨v.1,sub z v.2⟩) a))
    intro x t p
    refine ⟨inc x t p,fun h => (ThinnedSquare.dropLosers M C S W xs sub inc x t p).mpr
      ⟨h,Rank.smaller ?_ (Nat.lt_of_not_ge (col x h))⟩⟩
    have := fresh x t p
    unfold Sub pool seen C W without at *
    grind

end
end LinearMatroid.SampleFibre

namespace LinearMatroid.SampleFibre
variable {α : Type}

/-- Mark a vertex v. In the counting argument each orientation of an
idle edge v--w corresponds to a configuration with unique blocker w. -/
def idle (R : α → α → Prop) (Z : Mask α) (v : α) :=
  ¬ Z v ∧ ∀ u, Z u → ¬ R v u

def stable (R : α → α → Prop) (Z : Mask α) :=
  ∀ v, Z v → ∀ u, Z u → ¬ R v u

def single (R : α → α → Prop) (Z : Mask α) (v w : α) :=
  stable R Z ∧ Z w ∧ R v w ∧ ∀ u, Z u → R v u → u = w

theorem insertBlocker (R : α → α → Prop)
    (sym : ∀ a b, R a b → R b a) (irr : ∀ a, ¬ R a a)
    (Z : Mask α) (v w : α) :
    (stable R Z ∧ idle R Z v ∧ idle R Z w ∧ R v w) ↔
    (single R (add w Z) v w ∧ without (add w Z) w = Z) := by
  unfold stable idle single add without
  constructor
  · rintro ⟨s,h,k,e⟩
    refine ⟨⟨?_,Or.inl rfl,e,?_⟩,?_⟩
    · unfold stable
      grind
    · grind
    · funext a
      grind
  · rintro ⟨⟨s,m,e,u⟩,eq⟩
    unfold stable at s
    have no : ¬ Z w := by
      have := congrFun eq w
      grind
    grind

theorem removeBlocker (R : α → α → Prop) (Z : Mask α) (v w : α)
    (h : single R Z v w) :
    add w (without Z w) = Z := by
  funext a
  have := h.2.1
  unfold add without
  grind

end LinearMatroid.SampleFibre
