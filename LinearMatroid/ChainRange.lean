import LinearMatroid.Cover

/-! A known chain has simultaneous best and worst completions.
Outside comparisons may be arbitrary. -/
namespace LinearMatroid.ChainRange
open Classical
noncomputable section
variable {α : Type}

structure Strict (p : α → α → Prop) : Prop where
  irr : ∀ x, ¬p x x
  tr : ∀ {x y z}, p x y → p y z → p x z

structure Ext (p t : α → α → Prop) : Prop extends Strict t where
  tot : ∀ x y, x ≠ y → t x y ∨ t y x
  keep : ∀ {x y}, p x y → t x y

def Chain (p : α → α → Prop) (L : Mask α) :=
  ∀ x y, L x → L y → x ≠ y → p x y ∨ p y x

variable {p t : α → α → Prop} {L : Mask α}

/-- Larger sets of strict chain successors first. Break ties by putting
chain labels first, then use the given linear extension. -/
theorem first (s : Strict p) (e : Ext p t) (chain : Chain p L) :
    ∃ u, Ext p u ∧ ∀ x, L x → ∀ y, u y x ↔ p y x := by
  let d := fun a b => ∀ z, L z → p b z → p a z
  have dt {a b c} (h : d a b) (k : d b c) : d a c :=
    fun z l r => h z l (k z l r)
  have cmp (a b : α) : d a b ∨ d b a := by
    by_cases h : d a b
    · exact .inl h
    unfold d at h
    obtain ⟨z,l,bz,az⟩ := by simpa only [not_forall, Classical.not_imp] using h
    right
    intro w m aw
    have ne : z ≠ w := by rintro rfl; contradiction
    exact (chain z w l m ne).elim (s.tr bz) (fun wz => (az (s.tr aw wz)).elim)
  let k := fun a b => (L a ∧ ¬L b) ∨ ((L a ↔ L b) ∧ t a b)
  let u := fun a b => d a b ∧ (¬d b a ∨ k a b)
  have inc {a b} (h : p a b) : u a b := by
    refine ⟨fun _ _ r => s.tr h r, ?_⟩
    by_cases l : L b
    · exact .inl (fun r => s.irr b (r b l h))
    have := e.keep h
    unfold k
    grind
  refine ⟨u, ⟨⟨?_,?_⟩,?_,inc⟩,?_⟩
  · intro x
    have := e.irr x
    unfold u k
    grind
  · intro a b c ab bc
    refine ⟨dt ab.1 bc.1, or_iff_not_imp_left.mpr ?_⟩
    intro h
    have ca := Classical.byContradiction h
    have kab := ab.2.resolve_left (not_not.mpr (dt bc.1 ca))
    have kbc := bc.2.resolve_left (not_not.mpr (dt ca ab.1))
    have trans : t a b → t b c → t a c := fun i j => e.tr i j
    unfold k at *
    grind
  · intro a b ne
    have := cmp a b
    have := e.tot a b ne
    unfold u k
    grind
  · intro x l y
    refine ⟨fun h => ?_,inc⟩
    by_cases ly : L y
    · have ne : y ≠ x := by
        rintro rfl
        have := e.irr y
        unfold u k at h
        grind
      exact (chain y x ly l ne).resolve_right (fun r => s.irr y (h.1 y ly r))
    apply Classical.byContradiction; intro no
    have rev : d x y := by
      intro z m yz
      have ne : x ≠ z := by rintro rfl; contradiction
      exact (chain x z l m ne).resolve_right (fun r => no (s.tr yz r))
    have := h.2.resolve_left (not_not.mpr rev)
    unfold k at this
    grind

def win (M : Rank α) (u : α → α → Prop) (x : α) :=
  M.r (fun y => u y x) < M.r (add x (fun y => u y x))

theorem extremes (M : Rank α) (s : Strict p) (e : Ext p t) (chain : Chain p L) :
    ∃ u v, Ext p u ∧ Ext p v ∧ ∀ w, Ext p w → ∀ x, L x →
      (win M v x → win M w x) ∧ (win M w x → win M u x) := by
  obtain ⟨u,hu,lo⟩ := first s e chain
  have sr : Strict (flip p) := ⟨s.irr,fun i j => s.tr j i⟩
  have er : Ext (flip p) (flip t) :=
    ⟨⟨e.irr,fun i j => e.tr j i⟩,fun a b ne => (e.tot a b ne).symm,
      fun h => e.keep h⟩
  obtain ⟨r,hr,hi⟩ := first sr er (L := L) (fun x y a b n => (chain x y a b n).symm)
  refine ⟨u,flip r,hu,⟨⟨hr.irr,fun i j => hr.tr j i⟩,
    fun a b ne => (hr.tot a b ne).symm,fun h => hr.keep h⟩,?_⟩
  intro w hw x l
  refine ⟨fun h => Rank.smaller ?_ h, fun h => Rank.smaller ?_ h⟩
  · intro y yx
    have ne : x ≠ y := by rintro rfl; exact hw.irr _ yx
    exact (hr.tot x y ne).resolve_right
      (fun h => hw.irr y (hw.tr yx (hw.keep ((hi x l y).mp h))))
  · exact fun y h => hw.keep ((lo x l y).mp h)

def unsettled (M : Rank α) (p : α → α → Prop) (x : α) :=
  (∃ u, Ext p u ∧ win M u x) ∧ (∃ v, Ext p v ∧ ¬win M v x)

def count (M : Rank α) (u : α → α → Prop) (A : Mask α) :=
  sizeOfMask (fun x => A x ∧ win M u x)

/-- Only the still ambiguous labels in A need to be comparable.
One pair of extensions accounts for every remaining uncertainty. -/
theorem exactRange (M : Rank α) (s : Strict p) (e : Ext p t) (A : Mask α)
    (chain : Chain p (fun x => A x ∧ unsettled M p x)) (xs : List α) :
    ∃ u v, Ext p u ∧ Ext p v ∧
      count M v A xs + sizeOfMask (fun x => A x ∧ unsettled M p x) xs = count M u A xs ∧
      ∀ w, Ext p w → count M v A xs ≤ count M w A xs ∧ count M w A xs ≤ count M u A xs := by
  obtain ⟨u,v,hu,hv,h⟩ := extremes M s e chain
  have point (x : α) (a : A x) (w) (hw : Ext p w) :
      (win M v x → win M w x) ∧ (win M w x → win M u x) := by
    by_cases dec : unsettled M p x
    · exact h w hw x ⟨a,dec⟩
    exact ⟨fun y => Classical.byContradiction fun n => dec ⟨⟨v,hv,y⟩,w,hw,n⟩,
      fun y => Classical.byContradiction fun n => dec ⟨⟨w,hw,y⟩,u,hu,n⟩⟩
  refine ⟨u,v,hu,hv,?_,?_⟩
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      have diff (a : A x) : unsettled M p x ↔ win M u x ∧ ¬win M v x := by
        refine ⟨?_,fun z => ⟨⟨u,hu,z.1⟩,v,hv,z.2⟩⟩
        rintro ⟨⟨i,hi,yes⟩,j,hj,no⟩
        exact ⟨(point x a i hi).2 yes,fun y => no ((point x a j hj).1 y)⟩
      have := fun a => (point x a v hv).2
      simp only [count,sizeOfMask,tally] at ih ⊢
      grind
  · intro w hw
    induction xs with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons x xs ih =>
      have := fun a => point x a w hw
      simp only [count,sizeOfMask,tally] at ih ⊢
      grind
end
end LinearMatroid.ChainRange
