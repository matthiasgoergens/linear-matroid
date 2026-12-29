import LinearMatroid.CapRecord
import LinearMatroid.InversionMatch

namespace LinearMatroid.SplitGame

/-- An exact basis ordered first and then split into singletons. -/
theorem singletonGain (n b : Nat) (large : 2*b ≤ n) :
    n ≤ 2*(n - min n b) := by omega

/-- Abstract expected bills. Combine disjoint calls by addition,
different outcomes by mixing. The last parameter is the potential
available at the roots. A stopped retry has no net gain. -/
inductive Bill : Rat → Rat → Rat → Prop where
  | exact (v : Rat) (h : 0 ≤ v) : Bill 0 0 v
  | join {e f c d u v} : Bill e c u → Bill f d v →
      Bill (e+f) (c+d) (u+v)
  | mix {e f c d u v p : Rat} : 0 ≤ p → p ≤ 1 →
      Bill e c u → Bill f d v →
      Bill (p*e+(1-p)*f) (p*c+(1-p)*d) (p*u+(1-p)*v)
  | split {e c u f d v wrong : Rat} : Bill e c u →
      16*f + d + u ≤ v → wrong ≤ e+f → Bill wrong (c+d) v

theorem sound {e c v : Rat} (b : Bill e c v) : 16*e+c ≤ v := by
  induction b with
  | exact v h => grind
  | join _ _ a b => grind
  | @mix e f c d u v p hp hq _ _ a b =>
    have := Rat.mul_le_mul_of_nonneg_left a hp
    have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ 1-p by grind)
    grind
  | split _ _ _ ih => grind

/-- Removing the option of an empty round by conditioning on progress.
Costs are in units of the comparison price. -/
theorem retry (p gain loss price : Rat) (pos : 0 < p)
    (win : 0 < p*(gain-16*loss)-price) :
    16*loss + price/p ≤ gain := by
  have := Rat.div_mul_cancel (a := price) (show p ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_left _ pos
  grind

theorem repair {e c v : Rat} (b : Bill e c v) (pos : 0 ≤ c)
    (n children : Rat) (cap : v ≤ n) (square : 2*children ≤ n+12*e) :
    8*children ≤ 7*n := by
  have := sound b
  grind

open InversionMatch

/-- Stable grouping across a boundary block mixing winners and losers. -/
theorem stable {α : Type} (M : Rank α) (p q : Order α) (block : α → Nat)
    (first : ∀ x y, win M p x → ¬win M p y → block x ≤ block y)
    (keep : ∀ x y, block x ≤ block y → p.pos x < p.pos y → q.pos x < q.pos y) :
    win M p = win M q := by
  have no (x y : α) (h : paired M p q x y) : False := by
    obtain ⟨a,b⟩ := inversion h
    exact Nat.lt_asymm (keep x y (first x y h.1.1 h.2.1.2) a) b
  funext x
  apply propext
  constructor
  · intro w
    apply Classical.byContradiction
    intro l
    obtain ⟨y,h,_⟩ := matching w l
    exact no x y h
  · intro w
    apply Classical.byContradiction
    intro l
    obtain ⟨y,h,_⟩ := matching w l
    exact no y x (reversePair h)

theorem blocks (n k b : Nat) (two : 2 ≤ k) (endBlock : n < (k+1)*b) :
    n ≤ 3*(b*(k-1)) := by
  have h := Nat.mul_le_mul_right b two
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm b k]
  rw [Nat.add_mul, Nat.one_mul] at endBlock
  omega

end LinearMatroid.SplitGame
