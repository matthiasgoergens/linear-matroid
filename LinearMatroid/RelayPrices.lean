import LinearMatroid.ReciprocalPrices
import LinearMatroid.RelayForest

namespace LinearMatroid.RelayPrices
open ReciprocalPrices
variable {W Y : Type} {E : W → Y → Prop} {a : W → Nat} {b : Y → Nat}
  {f : Y → W} {g : W → Y} {k : Nat}

/-- A gap hitting each reciprocal pair gives an ordered pair of extreme
offers on each edge. L and R round to the next and previous allowed gaps. -/
theorem rounded (v : Valid E a b f g) (bound : ∀ y, b y < k)
    (D : Nat → Prop)
    (stab : ∀ z, g (f z) = z → ∃ t, D t ∧ a (f z) ≤ t ∧ t < b z)
    (L : W → Nat) (R : Y → Nat)
    (left : ∀ x t, D t → a x ≤ t → L x ≤ t)
    (right : ∀ y t, D t → t < b y → t ≤ R y)
    {x y} (e : E x y) : L x ≤ R y := by
  obtain ⟨fix,h₁,h₂⟩ := terminal v k y (bound y)
  obtain ⟨t,ht,l,r⟩ := stab _ fix
  exact Nat.le_trans (left x t ht (Nat.le_trans (Nat.le_trans (weak v e) h₁) l))
    (right y t ht (Nat.lt_of_lt_of_le r h₂))

/-- Each endpoint can supply its own public decoded value. Only the
selected endpoint must be accurate, and a whole interval is acceptable. -/
theorem mix (v : Valid E a b f g) (bound : ∀ y, b y < k)
    (L : W → Nat) (R : Y → Nat)
    (lower : ∀ x, a x ≤ L x) (upper : ∀ y, R y < b y)
    (q : Y → Nat)
    (between : ∀ z, g (f z) = z → L (f z) ≤ q z ∧ q z ≤ R z)
    (pick : W → Y) (adj : ∀ x, E x (pick x))
    (least : ∀ x y, E x y → q (walk f g k (pick x)) ≤ q (walk f g k y))
    {x y} (e : E x y) :
    a x ≤ q (walk f g k (pick x)) ∧
    q (walk f g k (pick x)) ≤ q (walk f g k y) ∧ q (walk f g k y) < b y := by
  apply prices v bound q _ pick adj least e
  intro z hz
  obtain ⟨l,r⟩ := between z hz
  exact ⟨Nat.le_trans (lower _) l, Nat.lt_of_le_of_lt r (upper z)⟩

end LinearMatroid.RelayPrices
