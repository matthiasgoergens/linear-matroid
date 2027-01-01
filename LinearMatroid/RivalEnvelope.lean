import Std

/-! Rational assignment envelopes for matchings after comparisons.
The two shores are X and its complement. -/
namespace LinearMatroid.RivalEnvelope
variable {α β : Type}

structure Data (α β : Type) where
  X : α → Prop
  D : α → α → Rat
  sym : ∀ i j, D i j = D j i
  tri : ∀ i j k, D i k ≤ D i j + D j k
  a : α → Rat
  b : α → Rat
  key : α → β
  same : ∀ i j, X i → ¬X j → b j + D i j < a i → key i = key j
  hi : α → Rat
  lo : α → Rat
  x : α → α
  y : α → α
  left : ∀ z, X (x z)
  right : ∀ z, ¬X (y z)
  top : ∀ z, hi z = a (x z) - D (x z) z
  bot : ∀ z, lo z = b (y z) + D z (y z)
  max : ∀ i z, X i → a i - D i z ≤ hi z
  min : ∀ j z, ¬X j → lo z ≤ b j + D z j

variable (m : Data α β)
def tag (z : α) := m.key (m.x z)

/-- Crossing between distinct upper and lower witnesses is safe. -/
theorem bridge (z w : α) (h : tag m z ≠ m.key (m.y w)) :
    m.hi z ≤ m.lo w + m.D z w := by
  have p := m.same _ _ (m.left z) (m.right w)
  have t := m.tri (m.x z) z (m.y w)
  have u := m.tri z w (m.y w)
  unfold tag at h
  rw [m.top,m.bot]
  grind

theorem active (z : α) (gap : m.lo z < m.hi z) :
    tag m z = m.key (m.y z) := by
  apply m.same _ _ (m.left z) (m.right z)
  rw [m.top,m.bot] at gap
  have := m.tri (m.x z) z (m.y z)
  grind

def choose (f : β → Bool) (z : α) :=
  if f (tag m z) then m.hi z else min (m.lo z) (m.hi z)

theorem lipschitz (f : β → Bool) (z w : α) :
    choose m f z ≤ choose m f w + m.D z w := by
  have a := m.max _ w (m.left z)
  have b := m.min _ z (m.right w)
  have u := m.tri (m.x z) z w
  have v := m.tri z w (m.y w)
  have e := m.top z
  have g := m.bot w
  have p := bridge m z w
  have h := active m w
  unfold choose
  grind

/-- Thresholds are expressed in local coordinates after removing c
and dividing by the perturbation size. -/
theorem selectedLeft (i : α) (t : Rat) (side : m.X i)
    (low : m.lo i < t) (yes : t ≤ m.a i) (high : t ≤ m.hi i) :
    m.key i = tag m i := by
  rw [active m i (by grind)]
  apply m.same _ _ side (m.right i)
  rw [m.bot] at low
  grind

theorem selectedRight (j : α) (t : Rat) (side : ¬m.X j)
    (yes : m.b j < t) (high : t ≤ m.hi j) :
    m.key j = tag m j := by
  symm
  apply m.same _ _ (m.left j) side
  rw [m.top] at high
  grind

theorem conflict (i j : α) (p q : Rat) (sameTag : tag m i = tag m j)
    (left : m.X i) (right : ¬m.X j)
    (low : m.lo i < p) (yes : p ≤ m.a i) (high : p ≤ m.hi i)
    (no : m.b j < q) (top : q ≤ m.hi j) :
    m.key i = m.key j ∧ (p = q → m.b j < m.a i) := by
  have := selectedLeft m i p left low yes high
  have := selectedRight m j q right no top
  grind

/-- Counts at one threshold. The two shore imbalances have been
centred against half the active population. -/
theorem threshold (value lo hi sel n loss K avg : Rat)
    (count : value ≤ (lo + hi)/2 + sel - n/2)
    (few : sel ≤ n/2 + loss + 4*K) (miss : loss ≤ lo+hi)
    (cut : K ≤ 2*avg-lo-hi) (pos : 0 ≤ lo+hi) :
    value ≤ 8*avg := by grind

theorem budget (fZ fX offset : Rat)
    (transport : offset ≤ fZ + fX) : fX - fZ + offset ≤ 2*fX := by grind

theorem integrated (score dual slack : Rat) (low : -slack ≤ score)
    (charge : score + dual ≤ 16*slack) : dual ≤ 17*slack := by grind

/-- With a buffer of six widths on allowed pairs, a path of
violations between maximizing witnesses stays in one width.
The previous opposite endpoint is within w, hence the next
same-side witness is within 2w of the starting witness. -/
theorem shortcut (w d a b next : Rat)
    (near : d ≤ 3*w) (lip : next ≤ a+2*w)
    (edge : b < next) (margin : d ≤ w ∨ a+6*w ≤ b+d) :
    d ≤ w := by grind

/-- W = Lw. The local thresholds differ by at most 3W on
the remaining opposite pairs of the same active component. -/
theorem buffered (d W a b p q : Rat)
    (near : d ≤ 3*W) (tilt : q ≤ p + 3*W)
    (yes : p ≤ a) (no : b < q) :
    ¬ a+6*W ≤ b+d := by grind

end LinearMatroid.RivalEnvelope
