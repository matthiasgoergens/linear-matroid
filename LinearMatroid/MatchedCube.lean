import LinearMatroid.RateCube
import LinearMatroid.SteepRates

/-! Matched switches. Use the whole convex hull of the seven certified
rates at each forecast, with the upper rate capped for product replay. -/
namespace LinearMatroid.MatchedCube

abbrev eps : Rat := 1/100000000
abbrev cap : Rat := 1-eps

/-- The intervals in SteepRates, with the top rate already capped. -/
def listed (q p : Rat) : Prop :=
  (q ≤ 436/1000 ∧ p = 22/100) ∨
  (425/1000 ≤ q ∧ q ≤ 470/1000 ∧ p = 45/100) ∨
  (466/1000 ≤ q ∧ q ≤ 493/1000 ∧ p = 55/100) ∨
  (490/1000 ≤ q ∧ q ≤ 518/1000 ∧ p = 625/1000) ∨
  (512/1000 ≤ q ∧ q ≤ 550/1000 ∧ p = 70/100) ∨
  (540/1000 ≤ q ∧ q ≤ 610/1000 ∧ p = 80/100) ∨
  (580/1000 ≤ q ∧ p = cap)

def allowed (q p : Rat) : Prop :=
  ∃ a b, listed q a ∧ listed q b ∧ a ≤ p ∧ p ≤ b

theorem controls (high low : Rat)
    (first : 1/2 + 31/100*(1-625/1000) ≤ high)
    (earlier : 1/2 ≤ low) (later : low ≤ 1/2+eps/2) :
    allowed high cap ∧ allowed low (625/1000) := by
  constructor
  · refine ⟨cap, cap, ?_⟩
    unfold listed
    grind
  · refine ⟨625/1000, 625/1000, ?_⟩
    unfold listed eps at *
    grind

theorem bounds (q p : Rat) (h : allowed q p) :
    22/100 ≤ p ∧ p ≤ 1 ∧ (64/100 ≤ q → p = cap) := by
  obtain ⟨a,b,ha,hb,_,_⟩ := h
  unfold listed cap eps at *
  grind

def close (q p : Rat) : Prop :=
  55/100-95/1000*p-1/1000 ≤ q ∧ q ≤ 55/100-95/1000*p+1/1000

theorem upper (q p r : Rat) (h : allowed q p) (near : close q r)
    (lo : 22/100 ≤ r) : p ≤ 7/10 := by
  obtain ⟨a,b,ha,hb,_,_⟩ := h
  unfold listed at hb
  unfold close at near
  grind

theorem lower (q p r : Rat) (h : allowed q p) (near : close q r)
    (hi : r ≤ 7/10) : 55/100 ≤ p := by
  obtain ⟨a,b,ha,hb,_,_⟩ := h
  unfold listed cap eps at ha
  unfold close at near
  grind

/-- Both endpoints have good pre-comparison estimates. On the endpoint
losing the comparison, even the nearest listed mixture is far away. -/
theorem switch (q s p r q' p' : Rat)
    (hp : allowed q p) (hr : allowed s r) (hp' : allowed q' p')
    (nq : close q r) (ns : close s p)
    (post : q' ≤ 55/100-19/100*r+1/1000) :
    5/100 < q-q' ∧ 1/10 ≤ p-p' ∧ q' ≤ 4465/10000 ∧ 55/100 ≤ p := by
  have up := upper q p r hp nq (bounds s r hr).1
  have ur := upper s r p hr ns (bounds q p hp).1
  have lp := lower q p r hp nq ur
  have lr := lower s r p hr ns up
  obtain ⟨a,b,ha,hb,_,_⟩ := hp'
  unfold listed at hb
  unfold close at nq
  grind

/-- To match again, change either the rate or the forecast. -/
theorem repair (p q' newP newQ : Rat) (old : 55/100 ≤ p)
    (now : q' ≤ 4465/10000) (matched : allowed newQ newP) :
    1/10 ≤ p-newP ∨ 19/1000 ≤ newQ-q' := by
  obtain ⟨a,b,ha,hb,_,_⟩ := matched
  unfold listed at hb
  grind

theorem distance (m good cost : Rat) (pos : 0 < m)
    (many : 4/10*m < good)
    (bill : good ≤ 10*cost + (1000/19)*(100/22)*cost) :
    3/100000*(50*m) < cost := by grind

theorem noise : (625/1000 : Rat)^24/2 + 25*eps < 7/1000000 := by
  decide +kernel

/-- Bad counts charge either endpoint before and just the losing one
afterwards. Each such event costs at least .001 times its sample rate. -/
theorem movement (m pre post good : Rat) (pos : 0 < m)
    (a : 22/100*1/1000*pre ≤ 7/1000000*m)
    (b : 22/100*1/1000*post ≤ 7/1000000*m)
    (count : m/2-2*pre-post ≤ good) :
    4/10000*(50*m) < 5/100*good ∧ 8/10000*(50*m) < 1/10*good := by
  grind

end LinearMatroid.MatchedCube
