import LinearMatroid.ExchangeCover

/-! Moving a set with no internal possible exchanges toward one end. -/
namespace LinearMatroid.FreeShore
open InversionMatch SwapComponents ExchangeCover
variable {α : Type} {M : Rank α} {p q t : Order α} {R : α → α → Prop}
  {W : Mask α} {x : α}

def covers (M : Rank α) (R : α → α → Prop) (W : Mask α) :=
  ∀ a b, edge M R a b → W a ∨ W b

/-- On the complement of W, every predecessor from W in p is still
a predecessor in q. The relative order off W is immaterial. -/
def forward (W : Mask α) (p q : Order α) :=
  ∀ a b, W a → ¬ W b → p.pos a < p.pos b → q.pos a < q.pos b

theorem witness (hp : respects R p) (hq : respects R q)
    (move : forward W p q) (out : ¬ W x) (w : win M q x) (l : ¬ win M p x) :
    ∃ y, ¬ W y ∧ crossing M R p q y x := by
  obtain ⟨y,h⟩ := existsDot w p
  have d := transpose h
  have yw := source d
  have ne : y ≠ x := fun e => l (e ▸ yw)
  obtain ⟨e,a,b⟩ := square hp hq d ne
  exact ⟨y,fun hy => Nat.lt_asymm b (move y x hy out a), yw,l,e,a,b⟩

theorem monotone (hp : respects R p) (hq : respects R q) (cov : covers M R W)
    (move : forward W p q) (out : ¬ W x) (w : win M q x) : win M p x := by
  apply Classical.byContradiction
  intro l
  obtain ⟨y,hy,_,_,e,_⟩ := witness hp hq move out w l
  exact (cov y x e).elim hy out

theorem fixed (hp : respects R p) (hq : respects R q) (ht : respects R t)
    (cov : covers M R W) (early : forward W p q) (late : forward W q t)
    (out : ¬ W x) (agree : win M p x ↔ win M t x) :
    win M q x ↔ win M p x :=
  ⟨monotone hp hq cov early out, fun w => monotone hq ht cov late out (agree.mp w)⟩

open Classical in
noncomputable def price (W : Mask α) (x : α) : Nat := if W x then 1 else 0

theorem distance (hp : respects R p) (hq : respects R q) (cov : covers M R W)
    (ground : List α) (full : ∀ a, a ∈ ground)
    (ys : List α) (nd : ys.Nodup) (miss : ∀ y ∈ ys, win M q y ∧ ¬win M p y) :
    ys.length ≤ (ground.map (price W)).sum := by
  have h := budget (fun _ : α => ()) (fun _ _ _ _ => rfl) hp hq ys nd miss
    ground full (price W) 1 (by
      intro a b _ cross
      rcases cov a b cross.2.2.1 with ha|hb
      · simp [price,ha]
      · simp [price,hb])
  simpa using h

theorem ambiguous (hp : respects R p) (ht : respects R t) (cov : covers M R W)
    (move : forward W p t) (ground : List α) (full : ∀ a, a ∈ ground)
    (ys : List α) (nd : ys.Nodup)
    (diff : ∀ y ∈ ys, ¬ W y ∧ ¬(win M p y ↔ win M t y)) :
    ys.length ≤ (ground.map (price W)).sum := by
  apply distance ht hp cov ground full ys nd
  intro y hy
  obtain ⟨outside,ne⟩ := diff y hy
  have := monotone hp ht cov move outside
  grind

end LinearMatroid.FreeShore
