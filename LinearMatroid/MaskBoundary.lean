import LinearMatroid.MaskReplay

/-! One-sided boundary of a monotone Boolean decision on product coins.
A rational support functional avoids square roots. -/
namespace LinearMatroid.MaskBoundary
open Posterior

theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have g : 0 ≤ -x := by grind
    have := Rat.mul_nonneg g g
    grind

def mix (p a b : Rat) := (1-p)*a+p*b

theorem splitVar (p a b : Rat) (hi : p ≤ 1/2)
    (ha : 0 ≤ a) (ua : a ≤ 1) :
    var (mix p a b) ≤ mix p ((1-(a-b)*(a-b))*var a+(a-b)*(a-b)) (var b) := by
  have := (bounded a ha ua).2
  have g := Rat.mul_nonneg (show 0 ≤ 1-p by grind)
    (Rat.mul_nonneg (sq (a-b)) (show 0 ≤ 1-var a-p by grind))
  unfold mix var at *
  grind

/-- Transport the coefficient of the remaining coordinates down
the zero branch. j records whether flipping this coin kills the bit. -/
theorem transport (c d t : Rat) (hd : d*d ≤ 1) (j : Rat) (bit : j = 0 ∨ j = 1) :
    2*t*c*d*j + (c*(1-d*d))*(c*(1-d*d))*t*t ≤ j+c*c*t*t := by
  have := Rat.mul_nonneg (sq (c*d*t)) (show 0 ≤ 1-d*d by grind)
  have := sq (c*d*t)
  have := sq (c*d*t-j)
  rcases bit with h|h <;> subst j <;> grind

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def avg (p : Rat) : (n : Nat) → (Bits n → Rat) → Rat
  | 0, f => f ()
  | n+1, f => mix p (avg p n (fun y => f (false,y))) (avg p n (fun y => f (true,y)))

def Down : (n : Nat) → (Bits n → Rat) → Prop
  | 0, f => f () = 0 ∨ f () = 1
  | n+1, f => Down n (fun y => f (false,y)) ∧ Down n (fun y => f (true,y)) ∧
      ∀ y : Bits n, f (true,y) ≤ f (false,y)

def piv : (n : Nat) → (Bits n → Rat) → Bits n → Rat
  | 0, _, _ => 0
  | n+1, f, (b,y) => piv n (fun z => f (b,z)) y +
      (if b then 0 else f (false,y)-f (true,y))

theorem bit {n} {f : Bits n → Rat} (hf : Down n f) (y : Bits n) :
    f y = 0 ∨ f y = 1 := by
  induction n with
  | zero => cases y; exact hf
  | succ n ih =>
    obtain ⟨b,z⟩ := y
    cases b
    · exact ih hf.1 z
    · exact ih hf.2.1 z

theorem combine (p a b x y : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (h : a ≤ x) (g : b ≤ y) : mix p a b ≤ mix p x y := by
  have := Rat.mul_nonneg lo (show 0 ≤ y-b by grind)
  have := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ x-a by grind)
  unfold mix
  grind

theorem linear {n} {f g u h : Bits n → Rat} (p c : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (rel : ∀ y, f y+c*(g y-u y) ≤ h y) :
    avg p n f+c*(avg p n g-avg p n u) ≤ avg p n h := by
  induction n with
  | zero => exact rel ()
  | succ n ih =>
    have a := ih (f := fun y => f (false,y)) (g := fun y => g (false,y))
      (u := fun y => u (false,y)) (h := fun y => h (false,y)) (fun y => rel (false,y))
    have b := ih (f := fun y => f (true,y)) (g := fun y => g (true,y))
      (u := fun y => u (true,y)) (h := fun y => h (true,y)) (fun y => rel (true,y))
    have := combine _ _ _ _ _ lo hi a b
    simp only [avg,mix] at *
    grind

theorem range {n} {f : Bits n → Rat} (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (hf : Down n f) : 0 ≤ avg p n f ∧ avg p n f ≤ 1 := by
  induction n with
  | zero => simp only [avg,Down] at *; grind
  | succ n ih =>
    obtain ⟨a,b⟩ := ih hf.1
    obtain ⟨d,e⟩ := ih hf.2.1
    have := combine _ _ _ _ _ lo hi a d
    have := combine _ _ _ _ _ lo hi b e
    simp only [avg,mix] at *
    grind

def credit (t c h : Rat) := if h = 0 then 0 else h+(1-c*c)*t*t

theorem pay (t c d h j : Rat) (hd : d*d ≤ 1) (hc : c*c ≤ 1)
    (hh : 0 ≤ h) (hj : j = 0 ∨ j = 1) :
    credit t c h+2*t*c*d*j ≤ credit t (c*(1-d*d)) (h+j) := by
  have := transport c d t hd j hj
  have := Rat.mul_nonneg (show 0 ≤ 1-c*c by grind) (sq t)
  unfold credit
  grind

theorem step (p t c a b x y u v : Rat) (lo : 0 ≤ p) (hi : p ≤ 1/2)
    (ht : 0 ≤ t) (hc : 0 ≤ c) (ha : 0 ≤ a) (ua : a ≤ 1)
    (left : 2*t*(c*(1-(a-b)*(a-b)))*var a + (x+2*t*c*(a-b)*(a-b)) ≤ u)
    (right : 2*t*c*var b+y ≤ v) :
    2*t*c*var (mix p a b)+mix p x y ≤ mix p u v := by
  have := combine _ _ _ _ _ lo (by grind) left right
  have s := splitVar p a b hi ha ua
  have := Rat.mul_nonneg (Rat.mul_nonneg ht hc) (show 0 ≤
    mix p ((1-(a-b)*(a-b))*var a+(a-b)*(a-b)) (var b)-var (mix p a b) by grind)
  unfold mix at *
  grind

theorem boundaryAux {n} {f : Bits n → Rat} (p t : Rat) (lo : 0 ≤ p) (hi : p ≤ 1/2)
    (ht : 0 ≤ t) (hf : Down n f) (c : Rat) (hc : 0 ≤ c) (uc : c ≤ 1)
    (h : Bits n → Rat) (hh : ∀ y, 0 ≤ h y) :
    2*t*c*var (avg p n f) + avg p n (fun y => credit t c (h y)) ≤
      avg p n (fun y => credit t 0 (h y+piv n f y)) := by
  induction n generalizing c with
  | zero =>
    have := sq (c*t)
    simp only [Down,avg,piv,var,credit] at *
    rcases hf with v|v <;> rw [v] <;> split <;> grind
  | succ n ih =>
    let A := fun y : Bits n => f (false,y)
    let B := fun y : Bits n => f (true,y)
    let d := avg p n A - avg p n B
    have ra := range p lo (by grind) hf.1
    have rb := range p lo (by grind) hf.2.1
    have hd : d*d ≤ 1 := by
      have l : -1 ≤ d := by unfold d A B; grind
      have r : d ≤ 1 := by unfold d A B; grind
      have := Rat.mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ 1+d by grind)
      grind
    have hc' : c*c ≤ 1 := by
      have := Rat.mul_nonneg hc (show 0 ≤ 1-c by grind)
      grind
    let H := fun y : Bits n => h (false,y)+(A y-B y)
    have diff (y : Bits n) : A y-B y = 0 ∨ A y-B y = 1 := by
      have := bit hf.1 y
      have := bit hf.2.1 y
      have := hf.2.2 y
      unfold A B
      grind
    have aux := linear (f := fun y => credit t c (h (false,y))) (g := A) (u := B)
      (h := fun y => credit t (c*(1-d*d)) (H y)) p (2*t*c*d) lo (by grind)
      (fun y => pay _ _ _ _ _ hd hc' (hh _) (diff y))
    have left := ih hf.1 (c*(1-d*d)) (Rat.mul_nonneg hc (by grind))
      (by have := Rat.mul_nonneg hc (sq d); grind) H
      (fun y => by have := hh (false,y); have := diff y; unfold H; grind)
    have right := ih hf.2.1 c hc uc (fun y => h (true,y)) (fun y => hh _)
    rw [avg,avg,avg]
    apply step _ _ _ _ _ _ _ _ _ lo hi ht hc ra.1 ra.2
    · have e : (fun y : Bits n => h (false,y)+piv (n+1) f (false,y)) =
          fun y => H y+piv n A y := by funext y; simp [H,piv,A,B]; grind
      have w := congrArg (fun z : Bits n → Rat => avg p n (fun y => credit t 0 (z y))) e
      simp only [A,B,d] at left aux w
      grind
    · have e : (fun y : Bits n => h (true,y)+piv (n+1) f (true,y)) =
          fun y => h (true,y)+piv n B y := by funext y; simp [piv,B]; grind
      have w := congrArg (fun z : Bits n → Rat => avg p n (fun y => credit t 0 (z y))) e
      unfold B at w
      grind

theorem zeroAvg (p : Rat) (n : Nat) : avg p n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,ih]; unfold mix; grind

/-- The bill on each mask is the number of fatal additions plus
t² once if any exist. Optimising t gives the geometric mean. -/
theorem boundary {n} {f : Bits n → Rat} (p t : Rat) (lo : 0 ≤ p) (hi : p ≤ 1/2)
    (ht : 0 ≤ t) (hf : Down n f) :
    2*t*var (avg p n f) ≤ avg p n (fun y =>
      if piv n f y = 0 then 0 else piv n f y+t*t) := by
  have h := boundaryAux p t lo hi ht hf 1 (by decide) (by decide) (fun _ => 0)
    (fun _ => Rat.le_refl)
  have e : (fun y => credit t 0 (0+piv n f y)) =
      (fun y => if piv n f y = 0 then 0 else piv n f y+t*t) := by
    funext y
    unfold credit
    grind
  have z : credit t 1 0 = 0 := by simp [credit]
  rw [e,z,zeroAvg] at h
  grind

theorem majority (a : Rat) (lo : 0 ≤ a) (hi : a ≤ 1) :
    (if a ≤ 1/2 then a else 1-a) ≤ 2*var a := by
  unfold var
  split
  · have := Rat.mul_nonneg lo (show 0 ≤ 1-2*a by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ 2*a-1 by grind)
    grind

end LinearMatroid.MaskBoundary
