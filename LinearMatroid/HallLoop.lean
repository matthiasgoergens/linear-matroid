import LinearMatroid.HallForest

/-! Combining overlapping branches and extracting a later losing label. -/
namespace LinearMatroid.HallLoop
open InversionMatch DirectExchange ExchangeCover SwapComponents HallDelay HallForest
variable {α : Type} {M : Rank α} {p : Order α}
    {R A : α → α → Prop} {S : Mask α}

/-- Each candidate can use a different branch. Nothing requires the
witnesses to have disjoint seeds. -/
theorem reuse {n : Node α} (ok : Valid M R A S p n)
    (branches : ∀ i, candidate M S n i →
      ∃ m, link n m i ∧ fires M S m i) :
    partner M R A S p n.col := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,f⟩ := find ok bad
  obtain ⟨m,l,h⟩ := branches i f.1
  exact incompatible l f h

open Classical in
theorem late {E : Mask α} {x : α} (hp : respects R p)
    (legal : ideal R E) (out : ¬ E x)
    (w : win M p x) (dead : ¬ raises M x E) :
    ∃ z, E z ∧ ¬ win M p z ∧ edge M R x z ∧ p.pos x < p.pos z := by
  let f := fun i => if E i then 0 else 1
  let q := ExchangeSaturation.refineOrder p f 2 (by intro i; unfold f; split <;> decide)
  have hq : respects R q := by
    intro i j h
    have le : f i ≤ f j := by
      have := legal i j h
      unfold f; split <;> split <;> grind
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right p.size le) (hp _ _ h)
  have lose : ¬ win M q x := by
    intro live
    apply dead
    refine Rank.smaller ?_ live
    intro i ei
    change f i * p.size + p.pos i < f x * p.size + p.pos x
    simp [f,ei,out]
    have := p.bound i
    omega
  obtain ⟨z,_,l,e,xz,zx⟩ := opposite hp hq w lose
  refine ⟨z,?_,l,e,xz⟩
  apply Classical.byContradiction
  intro ez
  change f z * p.size + p.pos z < f x * p.size + p.pos x at zx
  simp [f,ez,out] at zx
  omega

theorem obstruction {n : Node α} (hp : respects R p)
    (hq : respects R n.q)
    (anc : ∀ i, n.q.pos i < n.stop → S i → A i n.col ∧ i ≠ n.col)
    (before : ∀ i, n.q.pos i < n.stop → p.pos i < p.pos n.col → n.seed i)
    (w : win M p n.col) (legal : ideal R n.seed) (free : avail R n.seed n.col)
    (dead : ¬ raises M n.col (scan n.seed n.q n.stop))
    (bad : ¬ partner M R A S p n.col)
    (branches : ∀ i, candidate M S n i → ∃ m, link n m i ∧ fires M S m i) :
    ∃ z, n.seed z ∧ ¬ win M p z ∧ edge M R n.col z ∧ p.pos n.col < p.pos z := by
  apply late hp legal free.1 w
  intro live
  exact bad (reuse ⟨hq,anc,before,w,legal,free,live,dead⟩ branches)

end LinearMatroid.HallLoop
