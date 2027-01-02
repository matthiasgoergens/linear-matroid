import LinearMatroid.PoolFeedback

/-! Comparing two matched sampling experiments. -/
namespace LinearMatroid.TwoSlopes
open MaskBoundary

abbrev t : Rat := 117863/100000
abbrev s : Rat := 10541/10000
abbrev b : Rat := 18515/10000
abbrev d : Rat := 2955/10000
abbrev k : Rat := 1065/1000
abbrev c : Rat := 237136/100000
abbrev e : Rat := 102784/100000
abbrev C : Rat := 23716/10000
abbrev E : Rat := 98113/100000

def debit (p q r v : Rat) :=
  if q ≤ v then
    if p ≤ r then p*v-r*q else r*v-p*q
  else
    if p ≤ r then p*q-r*v else r*q-p*v

theorem transfer (p q r v u : Rat) (pl : 0 ≤ p) (rl : 0 ≤ r)
    (uq : u ≤ q) (uv : u ≤ v) :
    debit p q r v ≤ p*q+r*v-2*max p r*u := by
  have := Rat.mul_nonneg pl (show 0 ≤ q-u by grind)
  have := Rat.mul_nonneg rl (show 0 ≤ v-u by grind)
  have := Rat.mul_nonneg (show 0 ≤ max p r-p by grind) (show 0 ≤ v-u by grind)
  have := Rat.mul_nonneg (show 0 ≤ max p r-r by grind) (show 0 ≤ q-u by grind)
  have := Rat.mul_nonneg pl (show 0 ≤ v-u by grind)
  have := Rat.mul_nonneg rl (show 0 ≤ q-u by grind)
  by_cases hp : p ≤ r
  · rw [show max p r = r by grind] at *
    unfold debit; split <;> grind
  rw [show max p r = p by grind] at *
  unfold debit; split <;> grind

set_option maxHeartbeats 800000

def clip (x : Rat) := if x ≤ 1 then x else 1

theorem unchanged (q v : Rat) (ql : 0 ≤ q) (vl : 0 ≤ v) :
    0 ≤ debit (clip (t*q)) q (clip (t*v)) v := by
  by_cases a : t*q ≤ 1 <;> by_cases h : t*v ≤ 1
  · simp only [clip, ite_eq_left a, ite_eq_left h, debit]; unfold t at *; grind
  · simp only [clip, ite_eq_left a, ite_eq_right h, debit]
    have := Rat.mul_nonneg ql (show 0 ≤ t*v-1 by grind)
    unfold t at *
    grind
  · simp only [clip, ite_eq_right a, ite_eq_left h, debit]
    have := Rat.mul_nonneg vl (show 0 ≤ t*q-1 by grind)
    have := Rat.mul_nonneg vl (show 0 ≤ 1-t*v by grind)
    unfold t at *
    grind
  simp only [clip, ite_eq_right a, ite_eq_right h, debit]
  grind

theorem changed (q v : Rat) (ql : 287/1000 ≤ q) (qh : q ≤ 345/1000)
    (vl : 0 ≤ v) :
    let D := debit (clip (t*q)) q (clip (s*v)) v
    0-(t-s)*q*q ≤ D ∧ (39/100 ≤ v → (t-s)*(287/1000)*v ≤ D) := by
  intro D
  have := Rat.mul_nonneg (show 0 ≤ q-287/1000 by grind) vl
  have := Rat.mul_nonneg (show 0 ≤ q by grind) vl
  have := sq q
  have a : t*q ≤ 1 := by unfold t; grind
  simp only [D, debit, clip, ite_eq_left a]
  by_cases h : 1 < s*v
  · simp only [ite_eq_right (show ¬ s*v ≤ 1 by grind)]
    have := Rat.mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ s*v-1 by grind)
    unfold s t at *
    grind
  simp only [ite_eq_left (show s*v ≤ 1 by grind)]
  unfold s t at *
  by_cases g : v ≤ q
  · have := Rat.mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ q-v by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ v-q by grind) (show 0 ≤ v+q by grind)
  grind

def score (m a _f q z g : Rat) :=
  1-z-clip (m*q)+b*(clip (m*q)*q-d)+clip (m*q)*(g-a*d)

def low (a f q z g : Rat) :=
  z ≤ 42/100 ∧ (a*z-(a-f)*d)*(1-q) ≤ (1-z)*(g-(a-f)*d)

def post (a f q z g : Rat) :=
  f*(1-q)+(a-f)*d ≤ g ∨ low a f q z g

def quad (m a q : Rat) := 1-b*d-(1+m+m*a*d)*q+m*(b+a)*q*q

theorem cost (m a f q z g : Rat) (mq : m*q ≤ 1) (ql : 0 ≤ q)
    (_zq : z ≤ q) (ml : 0 ≤ m) (ch : low a f q z g) :
    (1-z)*(quad m a q-score m a f q z g) ≤
      ((1+m*(a-(a-f)*d))*q-1-(q-z))*(q-z) := by
  have := Rat.mul_le_mul_of_nonneg_left ch.2 (Rat.mul_nonneg ml ql)
  simp only [score, clip, ite_eq_left mq, quad]
  grind

theorem penalty (q z L A a K : Rat) (zh : z ≤ 42/100) (zq : z ≤ q)
    (bound : (1-z)*L ≤ (A*q-1-(q-z))*(q-z))
    (al : 0 ≤ A) (aa : A*a ≤ 1) (_kl : 0 ≤ K)
    (kk : A*A ≤ 4*K*(1-z)) :
    (q ≤ a → L ≤ 0) ∧ L ≤ K*(q-a)*(q-a) := by
  have := sq (q-z)
  have := Rat.mul_nonneg (show 0 ≤ 1-A*a by grind) (show 0 ≤ q-z by grind)
  constructor
  · intro l
    have := Rat.mul_nonneg (Rat.mul_nonneg al (show 0 ≤ a-q by grind)) (show 0 ≤ q-z by grind)
    by_cases bad : 0 < L
    · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
      grind
    grind
  by_cases bad : K*(q-a)*(q-a) < L
  · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    have := Rat.mul_le_mul_of_nonneg_right kk (sq (q-a))
    have := sq (A*(q-a)-2*(q-z))
    grind
  grind

abbrev a0 : Rat := 30056/100000
abbrev A0 : Rat := 1+t*(c-(c-e)*d)

theorem tight (q z L : Rat) (zh : z ≤ 42/100) (zq : z ≤ q)
    (qh : q ≤ 42/100)
    (bound : (1-z)*L ≤ (A0*q-1-(q-z))*(q-z)) :
    L ≤ 397/100*(q-a0)*(q-a0) := by
  by_cases h : z ≤ a0
  · exact (penalty q z L A0 a0 (397/100) zh zq bound
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold a0 A0 t c e d at *; grind)).2
  by_cases bad : 397/100*(q-a0)*(q-a0) < L
  · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    have := sq (z-a0)
    have := sq (q-a0)
    have := Rat.mul_nonneg (show 0 ≤ q-z by grind) (show 0 ≤ 1-A0*a0 by decide +kernel)
    have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ q-a0 by grind)
      (show 0 ≤ z-a0 by grind)) (show 0 ≤ A0-2-397/100*(q-a0) by
        unfold A0 t c e d a0 at *; grind)
    unfold A0 t c e d a0 at *
    grind
  grind

abbrev band (q : Rat) := 287/1000 ≤ q ∧ q ≤ 345/1000

def first (q L : Rat) :=
  -(6/10000) ≤ L ∧ (¬band q → 54/100000 ≤ L) ∧
  (band q → 8/100000 ≤ 3/5*L + 2/5*(1484/100000-k*(t-s)*q*q))

theorem enough (q L : Rat) (outside : 345/1000 < q) (hl : 54/100000 ≤ L) : first q L := by
  unfold first band k t s
  grind

theorem primary (q z g : Rat) (zl : 0 ≤ z) (zq : z ≤ q) (qh : q ≤ 1)
    (hp : post c e q z g) : first q (score t c e q z g) := by
  have ql : 0 ≤ q := by grind
  rcases hp with hi|lo
  · have := Rat.mul_le_mul_of_nonneg_left hi ql
    unfold first band score clip
    split
    · unfold k t s c e b d at *
      have := sq (q-68252/100000)
      have := sq (q-345/1000)
      grind
    unfold k t s c e b d at *
    grind
  have zh := lo.1
  by_cases cap : t*q ≤ 1
  · have h := cost t c e q z g cap ql zq (by decide +kernel) lo
    generalize score t c e q z g = L at *
    have a := penalty q z (quad t c q-L) A0 a0 (478/100) zh zq h
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold A0 t c e d; grind)
    by_cases sm : q ≤ a0
    · have := a.1 sm
      unfold first band quad t c b d s k a0 at *
      have := sq (q-30056/100000)
      have := sq (q-287/1000)
      grind
    by_cases med : q ≤ 42/100
    · have := tight q z (quad t c q-L) zh zq med h
      unfold first band quad t c b d s k a0 at *
      have := sq (q-30684/100000)
      have := sq (q-345/1000)
      have := sq (q-33637/100000)
      grind
    apply enough _ _ (by grind)
    have := a.2
    unfold quad t c b d a0 at *
    have := sq (q-42/100)
    grind
  apply enough _ _ (by unfold t at cap; grind)
  simp only [score, clip, ite_eq_right cap]
  have ch := lo.2
  have := Rat.mul_nonneg zl (show 0 ≤ 1-q by grind)
  unfold t c e b d at *
  by_cases bad : g < 1/5
  · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    grind
  grind

theorem secondary (v z g : Rat) (zl : 0 ≤ z) (zv : z ≤ v) (vh : v ≤ 1)
    (hp : post C E v z g) : -(56/100000) ≤ score t C E v z g := by
  have vl : 0 ≤ v := by grind
  rcases hp with hi|lo
  · have := Rat.mul_le_mul_of_nonneg_left hi vl
    unfold score clip
    split <;> unfold t C E b d at *
    · have := sq (v-66480/100000)
      grind
    grind
  have zh := lo.1
  by_cases cap : t*v ≤ 1
  · have h := cost t C E v z g cap vl zv (by decide +kernel) lo
    generalize score t C E v z g = L at *
    have a := penalty v z (quad t C v-L) (1+t*(C-(C-E)*d)) (302/1000)
      (474/100) zh zv h (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by unfold t C E d; grind)
    by_cases sm : v ≤ 302/1000
    · have := a.1 sm
      unfold quad t C b d at *
      have := sq (v-30182/100000)
      grind
    have := a.2
    unfold quad t C b d at *
    have := sq (v-302/1000)
    grind
  have ch := lo.2
  have := Rat.mul_nonneg zl (show 0 ≤ 1-v by grind)
  simp only [score, clip, ite_eq_right cap]
  unfold t C E b d at *
  by_cases bad : g < 1/5
  · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    grind
  grind

theorem slower (v z g : Rat) (zl : 0 ≤ z) (zv : z ≤ v) (vh : v ≤ 1)
    (hp : post C E v z g) :
    1484/100000 ≤ score s C E v z g ∨
    (39/100 ≤ v ∧ 12/10000 ≤ score s C E v z g + k*(t-s)*(287/1000)*v) := by
  have vl : 0 ≤ v := by grind
  rcases hp with hi|lo
  · have := Rat.mul_le_mul_of_nonneg_left hi vl
    unfold score clip
    split <;> unfold k t s C E b d at *
    · have := sq (v-70163/100000)
      have := sq (v-39/100)
      grind
    grind
  have zh := lo.1
  left
  by_cases cap : s*v ≤ 1
  · have h := cost s C E v z g cap vl zv (by decide +kernel) lo
    generalize score s C E v z g = L at *
    have a := penalty v z (quad s C v-L) (1+s*(C-(C-E)*d)) (326/1000)
      (41/10) zh zv h (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by unfold s C E d; grind)
    by_cases sm : v ≤ 326/1000
    · have := a.1 sm
      unfold quad s C b d at *
      have := sq (v-31369/100000)
      grind
    have := a.2
    unfold quad s C b d at *
    have := sq (v-326/1000)
    grind
  have ch := lo.2
  have := Rat.mul_nonneg zl (show 0 ≤ 1-v by grind)
  simp only [score, clip, ite_eq_right cap]
  unfold s C E b d at *
  by_cases bad : g < 1/5
  · have := Rat.mul_lt_mul_of_pos_left bad (show 0 < 1-z by grind)
    grind
  grind

theorem margin (q z g v y f : Rat) (zl : 0 ≤ z) (zq : z ≤ q) (qh : q ≤ 1)
    (hp : post c e q z g) (yl : 0 ≤ y) (yv : y ≤ v) (vh : v ≤ 1)
    (hr : post C E v y f) :
    let m := if band q then s else t
    8/100000 ≤ 3/5*score t c e q z g + 2/5*(score m C E v y f +
      k*debit (clip (t*q)) q (clip (m*v)) v) := by
  intro m
  have h := primary q z g zl zq qh hp
  unfold first at h
  by_cases hb : band q
  · have := h.2.2 hb
    have D := changed q v hb.1 hb.2 (by grind)
    simp only [m, ite_eq_left hb]
    rcases slower v y f yl yv vh hr with l|⟨a,l⟩
    · unfold k at *
      grind
    have := D.2 a
    unfold k at *
    grind
  have := h.2.1 hb
  have := unchanged q v (by grind) (by grind)
  have := secondary v y f yl yv vh hr
  simp only [m, ite_eq_right hb]
  unfold k
  grind

/-- Divide by m before summing when the slopes vary by label. -/
theorem squeeze (m a x y l h u v : Rat) (slope : m = t ∨ m = s)
    (a0 : 0 ≤ a) (a1 : a ≤ 1/2)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1-a)
    (uv : v ≤ u) (u1 : u ≤ 1)
    (lower : l = a+m*v ∨ l = 1-a)
    (upper : h ≤ a+m*u) (lo : x ≤ l) (hi : h ≤ y) :
    a*(y-x) ≤ m*(x*u-y*v) + 2*((l-x)+(y-h)) := by
  rcases lower with h'|h'
  · have := Rat.mul_le_mul_of_nonneg_left upper x0
    have := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind)
      (show 0 ≤ l-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right (show x ≤ 1 by grind)
      (show 0 ≤ y-h by grind)
    subst l
    grind
  · have := Rat.mul_le_mul_of_nonneg_left uv x0
    have := Rat.mul_le_mul_of_nonneg_left (show v ≤ 1 by grind)
      (show 0 ≤ y-x by grind)
    have := Rat.mul_le_mul_of_nonneg_right a1 (show 0 ≤ y-x by grind)
    rcases slope with rfl|rfl
    · unfold t at *; grind
    · unfold s at *; grind

theorem depth :
    (c-e)/b ≤ 76/100 ∧ (C-E)/b ≤ 76/100 ∧
    (76/100 : Rat)^45*(b*d) ≤ 1/100000 := by decide +kernel

end LinearMatroid.TwoSlopes
