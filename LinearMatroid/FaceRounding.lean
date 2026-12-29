import Std

namespace LinearMatroid.FaceRounding

/-- Abstract data used from a polytope. 'below' means inclusion of
minimal faces. Test losses are nonnegative affine slacks. -/
structure Scheme (X I : Type) where
  dim : X → Nat
  below : X → X → Prop
  refl : ∀ x, below x x
  trans : ∀ x y z, below x y → below y z → below x z
  loss : X → I → Rat
  nonneg : ∀ x i, 0 ≤ loss x i
  travel : ∀ x y, below y x → ∀ i, loss y i ≤ loss x i + (dim x : Rat)
  split : ∀ x, ∃ y z, below y x ∧ below z x ∧ dim y + dim z ≤ dim x ∧
    ∀ i, loss y i + loss z i = 2 * loss x i

namespace Scheme
variable {X I : Type} (s : Scheme X I)

theorem half (x : X) : ∃ y, s.below y x ∧ 2*s.dim y ≤ s.dim x ∧
    ∀ i, s.loss y i ≤ 2*s.loss x i := by
  obtain ⟨y,z,hy,hz,d,e⟩ := s.split x
  by_cases h : 2*s.dim y ≤ s.dim x
  · exact ⟨y,hy,h,fun i => by have := e i; have := s.nonneg z i; grind⟩
  · exact ⟨z,hz,by omega,fun i => by have := e i; have := s.nonneg y i; grind⟩

/-- One vertex works for all tests and all dyadic scales, even
when the scale and the test are picked after seeing that vertex. -/
theorem round (x : X) : ∃ b, s.below b x ∧ s.dim b = 0 ∧
    ∀ (i : I) (t : Nat), (2:Rat)^t * s.loss b i ≤
      ((2:Rat)^t)^2 * s.loss x i + (s.dim x : Rat) := by
  suffices ∀ n, ∀ p : X, s.dim p ≤ n → ∃ b, s.below b p ∧ s.dim b = 0 ∧
      ∀ (i : I) (t : Nat), (2:Rat)^t * s.loss b i ≤
        ((2:Rat)^t)^2 * s.loss p i + (s.dim p : Rat) from this _ x (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨p,s.refl p,by omega,?_⟩
    intro i t
    have g := s.nonneg p i
    have h : (1:Rat) ≤ 2^t := by
      induction t with
      | zero => simp
      | succ k ih => rw [Rat.pow_succ]; grind
    have := Rat.mul_le_mul_of_nonneg_right h g
    have := Rat.mul_le_mul_of_nonneg_left this (by grind : (0:Rat) ≤ 2^t)
    grind
  | succ n ih =>
    intro p hp
    obtain ⟨y,hy,hd,hg⟩ := s.half p
    obtain ⟨b,hb,db,bound⟩ := ih y (by omega)
    have sub := s.trans b y p hb hy
    refine ⟨b,sub,db,?_⟩
    intro i t
    cases t with
    | zero => simpa [show (1:Rat)^2 = 1 by decide] using s.travel p b sub i
    | succ k =>
      have d : 2*(s.dim y : Rat) ≤ s.dim p := by exact_mod_cast hd
      have v := bound i k
      have mul := Rat.mul_le_mul_of_nonneg_left (hg i)
        (show (0:Rat) ≤ ((2:Rat)^k)^2 by exact Rat.pow_nonneg (Rat.pow_nonneg (by decide)))
      rw [Rat.pow_succ (n:=k)]
      grind

/-- The expected cost of any leaf-dependent test is bounded using
a fixed depth truncation. 'bill' is the linear penalty for its root
slack. 'value' is the leaf loss less that penalty. -/
inductive Bet (s : Scheme X I) (bill : I → Rat) : X → Nat → Rat → Prop where
  | stop {x b i} (sub : s.below b x) :
      Bet s bill x 0 (s.loss b i - bill i)
  | toss {x y z a b t} (dim : s.dim y + s.dim z ≤ s.dim x)
      (mid : ∀ i, s.loss y i + s.loss z i = 2 * s.loss x i)
      (l : Bet s bill y t a) (r : Bet s bill z t b) :
      Bet s bill x (t+1) ((a+b)/2)

theorem adaptive {bill : I → Rat} {x t u} (play : s.Bet bill x t u)
    (charge : ∀ i, (2:Rat)^t * s.loss x i ≤ bill i) :
    (2:Rat)^t * u ≤ s.dim x := by
  induction play with
  | @stop x b i sub =>
    have := s.travel x b sub i
    have h := charge i
    simp at h ⊢
    grind
  | @toss x y z a b t hd mid l r ihl ihr =>
    have d : (s.dim y : Rat) + s.dim z ≤ s.dim x := by exact_mod_cast hd
    have h : (0:Rat) ≤ 2^t := Rat.pow_nonneg (by decide)
    rw [Rat.pow_succ] at charge ⊢
    have left := ihl (fun i => by
      have := Rat.mul_le_mul_of_nonneg_left (s.nonneg z i) h
      have := congrArg (fun q => (2:Rat)^t * q) (mid i)
      have := charge i
      grind)
    have right := ihr (fun i => by
      have := Rat.mul_le_mul_of_nonneg_left (s.nonneg y i) h
      have := congrArg (fun q => (2:Rat)^t * q) (mid i)
      have := charge i
      grind)
    grind

end Scheme
end LinearMatroid.FaceRounding

namespace LinearMatroid.FaceRounding

/-- If a remaining free coordinate has a partner in its class,
the per-class increase on any test is bounded by dimension.
Here i and j are the tested and untested counts in one class. -/
theorem travelClass (i j : Nat) (positive : 0 < i+j)
    (a b c d : Rat) (sum : a+b = c+d)
    (a0 : 0 ≤ a) (ci : c ≤ i) (bj : b ≤ j)
    (d0 : 0 ≤ d) : c-a ≤ ((i+j-1 : Nat) : Rat) := by
  have h : ((i+j-1 : Nat) : Rat) + 1 = (i:Rat) + j := by
    exact_mod_cast (show i+j-1+1 = i+j by omega)
  by_cases e : i = 0
  · subst i; grind
  · have : (1:Rat) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    grind

/-- A label occurs both inside and outside the twelve references. -/
theorem twelve (p : Rat) (m : Nat)
    (low : 0.0867 ≤ p) (high : p ≤ 0.9133)
    (lo : 12*p < (m:Rat)+1) (hi : (m:Rat) < 12*p+1) :
    1 ≤ m ∧ m ≤ 11 := by
  have b : (m:Rat) < 12 := by grind
  have c : m < 12 := by exact_mod_cast b
  cases m with
  | zero => grind
  | succ m => omega

end LinearMatroid.FaceRounding
