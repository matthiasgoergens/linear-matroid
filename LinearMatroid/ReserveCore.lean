import LinearMatroid.OneCap

/-! Even with complementary supplied bases, the coloured anchor problem
can realise two independent copies of a given rank function. -/
namespace LinearMatroid.ReserveCore
open OneCap

-- n = q+r, with core subset cardinality p and rank g.
def score (q r u v p g : Nat) := value (2*(q+r)) (2*q) p g u v
def fits (q r u v p g : Nat) := score q r u v p g = p+u+v

theorem bases (q r : Nat) :
    score q r (2*q) (2*r) 0 0 = 2*(q+r) ∧
    score q r q r (q+r) r = 2*(q+r) := by
  unfold score value
  omega

/-- Each colour contains q early anchors. Splitting all 2q special
outsiders forces independence of both core subsets. Conversely the
balanced split always witnesses feasibility. -/
theorem project (q r a b g h : Nat) (ga : g ≤ a) (hb : h ≤ b)
    (gr : g ≤ r) (hr : h ≤ r) :
    (∃ i j k l, i+j = 2*q ∧ k+l = 2*r ∧
      fits q r (q+i) k a g ∧ fits q r (q+j) l b h) ↔
      g = a ∧ h = b := by
  unfold fits score value
  constructor
  · rintro ⟨i,j,k,l,_,_,_,_⟩
    omega
  · intro _
    exact ⟨q,q,r,r,by omega,by omega,by omega,by omega⟩

/-- The two blocks of outsiders can use public boundary labels as
targets. The first inequality of each pair is the win test in the
largest permitted context, the second the loss test in the smallest. -/
theorem early (q r : Nat) (pos : 0 < q) :
    score q r (q-1+(q-1)) r 0 0 < score q r (q+(q-1)) r 0 0 ∧
    score q r (2*q+1) r 0 0 = score q r (2*q) r 0 0 := by
  unfold score value
  omega

theorem late (q r : Nat) (pos : 0 < r) :
    score q r (2*q) (r-1) (q+r) r < score q r (2*q) r (q+r) r ∧
    score q r (2*q) (r+2) (q+r) r = score q r (2*q) (r+1) (q+r) r := by
  unfold score value
  omega

end LinearMatroid.ReserveCore
