import LinearMatroid.HallPair

/-! A barrier to covering missed winners by nested seeds, even with
independently chosen scan orders. -/
namespace LinearMatroid.ScanBarrier
open InversionMatch DirectExchange SwapComponents
variable {α : Type} {M : Rank α} {P A : α → α → Prop}
  {a b c e t : α} {p : Order α} {K : Mask α}

def succeeds (M : Rank α) (P A : α → α → Prop) (p : Order α)
    (K : Mask α) (a : α) :=
  ideal P K ∧ ¬ K a ∧ ∃ x, A a x ∧
    raises M a (scan K p (p.pos x)) ∧ ¬ raises M a (scan K p (p.pos x + 1))

/-- The scan must already have taken the gate c. Otherwise b is absent
from the seed, and the first death is exactly b. -/
theorem gate (ok : succeeds M P A p K a) (cb : P c b) (ab : ¬ A a b)
    (atp : P a t) (apart : raises M a (fun z => z ≠ a ∧ z ≠ b ∧ z ≠ t))
    (triangle : ¬ raises M a (fun z => z = b ∨ z = e))
    (eb : p.pos e < p.pos b) (ba : p.pos b < p.pos a) (pt : p.pos a < p.pos t) : K c := by
  obtain ⟨idk,fresh,x,ax,live,dead⟩ := ok
  apply Classical.byContradiction
  intro nc
  have nb := fun h => nc (idk c b cb h)
  have bat := Nat.lt_trans ba (show p.pos a < p.pos t from pt)
  by_cases lt : p.pos x < p.pos b
  · apply dead
    refine Rank.smaller ?_ apart
    intro z hz
    rcases hz with hz | hz
    · exact ⟨fun h => fresh (h ▸ hz), fun h => nb (h ▸ hz),
        fun h => fresh (idk a t atp (h ▸ hz))⟩
    · exact ⟨by intro h; subst z; omega, by intro h; subst z; omega,
        by intro h; subst z; omega⟩
  have ne : p.pos x ≠ p.pos b := fun h => ab (p.inj h ▸ ax)
  apply triangle
  refine Rank.smaller ?_ live
  intro z hz
  right
  rcases hz with rfl | rfl <;> omega

/-- A successful scan starts live. -/
theorem start (ok : succeeds M P A p K a) : raises M a K := by
  obtain ⟨_,_,_,_,w,_⟩ := ok
  exact Rank.smaller (fun _ h => Or.inl h) w

/-- After an earlier group's gate has been used, the second group
cannot scan both a and t. The two orders may be unrelated. -/
theorem loss {h g : α} {L : Mask α} {q : Order α}
    (ok : succeeds M P A p K a) (next : succeeds M P A q L t)
    (atp : P a t) (hg : P h g) (prior : K g)
    (nested : Sub (add a K) L ∨ Sub (add t L) K)
    (dep : ¬ raises M t (fun z => z = a ∨ z = h)) : False := by
  rcases nested with s | s
  · apply dep
    refine Rank.smaller ?_ (start next)
    intro z hz
    rcases hz with rfl | rfl
    · exact s _ (Or.inl rfl)
    · exact s _ (Or.inr (ok.1 _ g hg prior))
  · exact ok.2.1 (ok.1 a t atp (s t (Or.inl rfl)))

end LinearMatroid.ScanBarrier
