import LinearMatroid.BatchGraph
import LinearMatroid.InversionMatch

/-! Before the query answers, ask whether some orientation permits a batch.
Work in the minor on the two disjoint bases. -/
namespace LinearMatroid.BatchIntervals
open ChainRange RangeUnion AnchorRounds BatchGraph BatchDistance Classical
noncomputable section
variable {α : Type} {r s g p : Rel α} {W : Mask α} {a b L H : α → Nat}

structure Core (W : Mask α) (r s : Rel α) : Prop where
  left : ∀ x y, r x y → ¬W x ∧ W y
  right : ∀ x y, s x y → W x ∧ ¬W y
  symmetric : ∀ y, W y → ∃ x, r x y ∧ s y x

/-- X labels are points. W labels run from their first new partner
to their last old partner, in a specified order of X. -/
structure Ends (W : Mask α) (r s : Rel α) (a L H : α → Nat) : Prop where
  point : ∀ x, ¬W x → L x = a x ∧ H x = a x
  first : ∀ y, W y → ∃ x, s y x ∧ L y = a x
  last : ∀ y, W y → ∃ x, r x y ∧ H y = a x
  lower : ∀ y x, s y x → L y ≤ a x
  upper : ∀ x y, r x y → a x ≤ H y

def separated (g : Rel α) (L H : α → Nat) :=
  ∀ x y, g x y → H x < L y ∨ H y < L x

def oriented (g p : Rel α) := ∀ x y, g x y → p x y ∨ p y x

theorem necessary (e : Ends W r s a L H)
    (q : oriented g p) (h : Batch p r s a b) : separated g L H := by
  have inside (x : α) : b x ≤ L x ∧ H x ≤ a x := by
    by_cases w : W x
    · obtain ⟨y,t,u⟩ := e.first x w
      obtain ⟨z,j,k⟩ := e.last x w
      have := h.new x y t
      have := h.old z x j
      have := h.le y
      omega
    · obtain ⟨l,r⟩ := e.point x w
      have := h.le x
      omega
  have step (x y) (xy : p x y) : H x < L y := by
    have ne : x ≠ y := by
      rintro rfl
      have t := h.legal (fun _ => True)
      exact t.irr _ (t.keep xy)
    have t := (h.legal (fun i => i = y)).keep xy
    simp [earlier,mix,ne] at t
    have := inside x; have := inside y
    omega
  exact fun x y xy => (q x y xy).imp (step x y) (step y x)

theorem sufficient (c : Core W r s) (e : Ends W r s a L H)
    (q : separated g L H) (n : Nat) (d : α → Nat)
    (inj : ∀ x y, d x = d y → x = y) (lim : ∀ x, d x < n) :
    ∃ p u v, oriented g p ∧ Batch p r s u v := by
  let high := fun x => 3 * H x + if W x then 2 else 1
  let low := fun x => 3 * L x + if W x then 0 else 1
  let u := key n d high
  let v := key n d low
  let t : Rel α := fun x y => H x < L y
  have mono (x) : v x ≤ u x := by
    have l : low x ≤ high x := by
      unfold low high
      by_cases w : W x
      · obtain ⟨z,i,j⟩ := c.symmetric x w
        have := e.upper z x i; have := e.lower x z j
        simp only [w,ite_true]; omega
      · obtain ⟨l,h⟩ := e.point x w; simp [w,l,h]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n l) _
  refine ⟨t,u,v,q,⟨?_,?_,mono,?_⟩⟩
  · intro x y h
    obtain ⟨i,j⟩ := c.left x y h
    have := (e.point x i).2
    have := e.upper x y h
    exact lex (show high x < high y by simp [high,i,j]; omega) (lim x)
  · intro x y h
    obtain ⟨i,j⟩ := c.right x y h
    have := (e.point y j).1
    have := e.lower x y h
    exact lex (show low x < low y by simp [low,i,j]; omega) (lim x)
  · have sep : distinct u v := by
      have aux (x y : α) (ne : x ≠ y) (i j : Nat) : i*n+d x ≠ j*n+d y := by
        have l : i < j → i*n+d x < j*n+d y := fun r => lex r (lim x)
        have r : j < i → j*n+d y < i*n+d x := fun r => lex r (lim y)
        have := inj x y
        grind
      intro x y ne i j h z
      rcases h with rfl|rfl <;> rcases z with rfl|rfl <;> exact aux x y ne _ _
    intro S
    apply AnchorRounds.legal sep S
    intro x y h
    have l : high x < low y := by unfold high low; unfold t at h; grind
    have step : u x < v y := lex l (lim x)
    have := mono x; have := mono y
    unfold mix; grind

open InversionMatch

/-- After an X prefix, a W element can be lost only between its two
exchange endpoints. The two implications state the fundamental circuit
tests for the X and W bases respectively. -/
structure Window (M : Rank α) (W : Mask α) (u : Order α)
    (L H : α → Nat) : Prop where
  late : ∀ w, W w → ∀ x, ¬W x → H w < u.pos x →
    ¬ M.r (fun z => u.pos z < u.pos x) < M.r (add w (fun z => u.pos z < u.pos x))
  early : ∀ w, W w → ∀ x, ¬W x → u.pos x < L w →
    let S := fun z => u.pos z ≤ u.pos x ∨ (W z ∧ z ≠ w)
    M.r S < M.r (add w S)

variable {M : Rank α} {u v : Order α}

theorem inside (h : Window M W u L H)
    (firstW : ∀ w z, W w → v.pos z < v.pos w → W z)
    {x w : α} (hx : ¬W x) (hw : W w) (d : dot M u v x w) :
    L w ≤ u.pos x ∧ u.pos x ≤ H w := by
  have e := transpose d
  constructor
  · apply Nat.le_of_not_gt
    intro l
    apply e.2
    refine Rank.smaller ?_ (h.early w hw x hx l)
    intro z t
    rcases t with r|r
    · exact .inr ⟨firstW w z hw r,fun eq => by subst z; omega⟩
    · exact .inl (by omega)
  · apply Nat.le_of_not_gt
    intro l
    exact h.late w hw x hx l (Rank.smaller (fun _ t => .inr t) e.1)

theorem matching (h : Window M W u L H)
    (firstW : ∀ w z, W w → v.pos z < v.pos w → W z)
    (left : ∀ x, InversionMatch.win M u x ↔ ¬W x)
    (right : ∀ w, InversionMatch.win M v w ↔ W w) :
    (∀ x, ¬W x → ∃ w, W w ∧ dot M u v x w ∧ L w ≤ u.pos x ∧ u.pos x ≤ H w) ∧
    (∀ w, W w → ∃ x, ¬W x ∧ dot M u v x w ∧ L w ≤ u.pos x ∧ u.pos x ≤ H w) ∧
    (∀ x w z, dot M u v x w → dot M u v x z → w = z) ∧
    (∀ w x y, dot M u v x w → dot M u v y w → x = y) := by
  refine ⟨?_,?_,fun _ _ _ i j => unique i j,fun _ _ _ i j => unique (transpose i) (transpose j)⟩
  · intro x hx
    obtain ⟨w,d⟩ := existsDot ((left x).mpr hx) v
    have hw := (right w).mp (source (transpose d))
    exact ⟨w,hw,d,inside h firstW hx hw d⟩
  · intro w hw
    obtain ⟨x,d⟩ := existsDot ((right w).mpr hw) u
    have hx := (left x).mp (source (transpose d))
    exact ⟨x,hx,transpose d,inside h firstW hx hw (transpose d)⟩

end
end LinearMatroid.BatchIntervals
