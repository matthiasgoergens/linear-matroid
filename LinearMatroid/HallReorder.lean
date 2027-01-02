import LinearMatroid.HallPair

/-! Strengthen the public order once. Partners found after reordering
transfer back to the original order. -/
namespace LinearMatroid.HallReorder
open InversionMatch ExchangeCover SwapComponents HallPair
variable {α : Type} {M : Rank α} {p r : Order α} {P A : α → α → Prop}
    {x y : α}

def common (A : α → α → Prop) (p : Order α) (i j : α) :=
  A i j ∧ p.pos i < p.pos j

theorem weaken (hp : respects P p) (sub : ∀ i j, P i j → A i j)
    (e : edge M (common A p) y x) : edge M P y x := by
  have h (i j : α) (a : P i j) : common A p i j := ⟨sub i j a,hp i j a⟩
  obtain ⟨ne,I,id,ay,ax,l⟩ := e
  exact ⟨ne,I,fun i j a => id i j (h i j a),
    ⟨ay.1,fun i a => ay.2 i (h _ _ a)⟩,⟨ax.1,fun i a => ax.2 i (h _ _ a)⟩,l⟩

theorem reversed (a : A y x) (e : edge M (common A p) y x) :
    p.pos x < p.pos y := by
  obtain ⟨ne,_,_,ay,ax,_⟩ := e
  have d : p.pos y ≠ p.pos x := fun h => ne (p.inj h)
  have n : ¬ p.pos y < p.pos x := fun h => ay.1 (ax.2 y ⟨a,h⟩)
  omega

theorem transport (hp : respects P p) (sub : ∀ i j, P i j → A i j)
    (same : ∀ i, win M r i ↔ win M p i)
    (a : A y x) (e : edge M (common A p) y x) (w : win M r x) :
    hit M P A p y x :=
  ⟨(same x).mp w,weaken hp sub e,a,reversed a e⟩

/-- The reordered partner graph is contained in the original one. -/
theorem subset (same : ∀ i, win M r i ↔ win M p i)
    (a : hit M (common A p) A r y x) :
    hit M (common A p) A p y x :=
  ⟨(same x).mp a.1,a.2.1,a.2.2.1,reversed a.2.2.1 a.2.1⟩

/-- Put all labels except x and its strict successors before x,
preserving the original order within the suffix. -/
theorem delay {B : α → α → Prop} (hp : respects B p)
    (tr : ∀ i j k, B i j → B j k → B i k) (x : α) :
    ∃ r : Order α, respects B r ∧
      (∀ v, v ≠ x → ¬ B x v → r.pos v < r.pos x) ∧
      (∀ v, r.pos x < r.pos v → B x v) ∧
      (∀ v w, r.pos x < r.pos v → r.pos v < r.pos w → p.pos v < p.pos w) := by
  obtain ⟨r,hr,h,st⟩ := front hp (down tr x)
  have early (v : α) (ne : v ≠ x) (n : ¬ B x v) : r.pos v < r.pos x :=
    Nat.lt_of_lt_of_le ((h v).mp ⟨ne,n⟩)
      (Nat.le_of_not_gt (mt (h x).mpr (fun g => g.1 rfl)))
  have late (v : α) (l : r.pos x < r.pos v) : B x v := by
    apply Classical.byContradiction
    exact fun n => Nat.lt_asymm l (early v (fun e => Nat.lt_irrefl _ (e ▸ l)) n)
  refine ⟨r,hr,early,late,?_⟩
  intro v w l vw
  have ne : p.pos w ≠ p.pos v := fun e => Nat.lt_irrefl _ (p.inj e ▸ vw)
  have n : ¬ p.pos w < p.pos v :=
    fun e => Nat.lt_asymm vw (st w v (fun g => g.2 (late v l)) e)
  omega

end LinearMatroid.HallReorder
