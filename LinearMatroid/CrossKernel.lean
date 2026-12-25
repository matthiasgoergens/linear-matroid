import Std

/-! A spectral bound for biased intersecting families. A word with j
ones has unnormalised mass w^j. The bias is w / (1+w). -/
namespace LinearMatroid.CrossRelease

abbrev Word := List Bool
abbrev Fn := Word → Rat
abbrev Seq := Nat → Rat

def headAt (f : Fn) (b : Bool) : Fn := fun x => f (b :: x)
def mix (w : Rat) (f g : Fn) : Fn := fun x => f x + w * g x
def gap (f g : Fn) : Fn := fun x => f x - g x
def avg (w : Rat) (f : Fn) := mix w (headAt f false) (headAt f true)
def diff (f : Fn) := gap (headAt f false) (headAt f true)

def shift (l : Seq) : Seq := fun k => l (k+1)
def both (w : Rat) (l : Seq) : Seq := fun k => w*l k + l (k+1)
def neither (w : Rat) (l : Seq) : Seq := fun k => l k + w*l (k+1)
def single (l : Seq) : Seq := fun k => l k - l (k+1)

def mass (w : Rat) : Nat → Fn → Rat
  | 0, f => f []
  | n+1, f => mass w n (avg w f)

def norm (w : Rat) : Nat → Fn → Rat
  | 0, f => f [] * f []
  | n+1, f => norm w n (headAt f false) + w * norm w n (headAt f true)

def kernel (w : Rat) : Nat → Seq → Fn → Fn → Rat
  | 0, l, f, g => l 0 * f [] * g []
  | n+1, l, f, g => kernel w n l (avg w f) (avg w g) +
      w * kernel w n (shift l) (diff f) (diff g)

/-- Expand one coordinate. The both-ones term replaces l by (w+shift)l. -/
theorem expand (w : Rat) (n : Nat) (l : Seq) (f a g b : Fn) :
    kernel w n l (mix w f a) (mix w g b) +
      w * kernel w n (shift l) (gap f a) (gap g b) =
    kernel w n (neither w l) f g +
      w * kernel w n (single l) a g +
      w * kernel w n (single l) f b +
      w * kernel w n (both w l) a b := by
  induction n generalizing l f a g b with
  | zero => simp [kernel,shift,neither,both,single,mix,gap]; grind
  | succ n ih =>
    have am (x y : Fn) : avg w (mix w x y) = mix w (avg w x) (avg w y) := by
      funext z; simp [avg,headAt,mix]; grind
    have ag (x y : Fn) : avg w (gap x y) = gap (avg w x) (avg w y) := by
      funext z; simp [avg,headAt,mix,gap]; grind
    have dm (x y : Fn) : diff (mix w x y) = mix w (diff x) (diff y) := by
      funext z; simp [diff,headAt,mix,gap]; grind
    have dg (x y : Fn) : diff (gap x y) = gap (diff x) (diff y) := by
      funext z; simp [diff,headAt,gap]; grind
    have p := ih l (avg w f) (avg w a) (avg w g) (avg w b)
    have q := ih (shift l) (diff f) (diff a) (diff g) (diff b)
    simp only [kernel,am,ag,dm,dg]
    rw [show shift (neither w l) = neither w (shift l) from rfl,
        show shift (single l) = single (shift l) from rfl,
        show shift (both w l) = both w (shift l) from rfl]
    grind

def common : Word → Word → Nat
  | a::s, b::t => common s t + if a && b then 1 else 0
  | _, _ => 0

def vanish (w : Rat) : Nat → Seq → Prop
  | 0, l => ∀ k, l k = 0
  | t+1, l => vanish w t (both w l)

theorem killed (w : Rat) (t : Nat) (l : Seq) (h : vanish w t l) :
    vanish w t (neither w l) ∧ vanish w t (single l) := by
  induction t generalizing l with
  | zero =>
    simp only [vanish] at *
    simp [neither,single,h]; grind
  | succ t ih =>
    have a : both w (neither w l) = neither w (both w l) := by
      funext k; simp [both,neither]; grind
    have b : both w (single l) = single (both w l) := by
      funext k; simp [both,single]; grind
    simp only [vanish,a,b] at *
    exact ih (both w l) h

theorem zeroSeq (w : Rat) (n : Nat) (l : Seq) (f g : Fn) (h : ∀ k, l k = 0) :
    kernel w n l f g = 0 := by
  induction n generalizing l f g with
  | zero => simp [kernel,h]
  | succ n ih =>
    rw [kernel, ih l _ _ h, ih (shift l) _ _ (fun k => h _)]
    simp; grind

theorem orthogonal (w : Rat) (n t : Nat) (l : Seq) (f g : Fn)
    (v : vanish w t l)
    (cross : ∀ x y : Word, x.length = n → y.length = n →
      f x ≠ 0 → g y ≠ 0 → t ≤ common x y) : kernel w n l f g = 0 := by
  induction n generalizing t l f g with
  | zero =>
    cases t with
    | zero => exact zeroSeq w 0 l f g v
    | succ t =>
      have h := cross [] [] rfl rfl
      simp [common] at h
      simp only [kernel]; grind
  | succ n ih =>
    cases t with
    | zero => exact zeroSeq w _ l f g v
    | succ t =>
      obtain ⟨u,z⟩ := killed w _ l v
      have step (a b : Bool) := fun (x y : Word) (hx : x.length = n) (hy : y.length = n) =>
        cross (a::x) (b::y) (by simp [hx]) (by simp [hy])
      rw [kernel, avg, avg, diff, diff, expand]
      rw [ih _ _ _ _ u (by simpa [headAt,common] using step false false),
          ih _ _ _ _ z (by simpa [headAt,common] using step true false),
          ih _ _ _ _ z (by simpa [headAt,common] using step false true),
          ih t _ _ _ (show vanish w t (both w l) from v)
            (by simpa [headAt,common] using step true true)]
      simp <;> grind


theorem linear (w : Rat) (n : Nat) (f g : Fn) :
    mass w n (mix w f g) = mass w n f + w * mass w n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have eq : avg w (mix w f g) = mix w (avg w f) (avg w g) := by
      funext z; simp [avg,mix,headAt]; grind
    simp only [mass,eq,ih]

theorem binary (w : Rat) (n : Nat) (f : Fn)
    (ok : ∀ x : Word, x.length = n → f x = 0 ∨ f x = 1) :
    norm w n f = mass w n f := by
  induction n generalizing f with
  | zero =>
    have := ok [] rfl
    simp only [norm,mass]; grind
  | succ n ih =>
    have step (b : Bool) (x : Word) (h : x.length = n) := ok (b::x) (by simp [h])
    rw [norm,mass,avg,linear,ih (headAt f false) (step false),ih (headAt f true) (step true)]

theorem energy (w : Rat) (n : Nat) (f g : Fn) :
    norm w n (mix w f g) + w * norm w n (gap f g) =
      (1+w)*(norm w n f + w * norm w n g) := by
  induction n generalizing f g with
  | zero => simp only [norm,mix,gap]; grind
  | succ n ih =>
    have p := ih (headAt f false) (headAt g false)
    have q := ih (headAt f true) (headAt g true)
    have a (b : Bool) : headAt (mix w f g) b = mix w (headAt f b) (headAt g b) := rfl
    have c (b : Bool) : headAt (gap f g) b = gap (headAt f b) (headAt g b) := rfl
    simp only [norm,a,c]
    grind

/-- Spectral lower bound, keeping the constant coefficient separately. -/
theorem positive (w c : Rat) (n : Nat) (l : Seq) (f : Fn)
    (lo : 0 ≤ w) (bound : ∀ k, -c ≤ l k) :
    (l 0 + c) * mass w n f * mass w n f ≤
      kernel w n l f f + c * (1+w)^n * norm w n f := by
  induction n generalizing f l with
  | zero => simp [mass,kernel,norm]; grind
  | succ n ih =>
    have p := ih l (avg w f) bound
    have q := ih (shift l) (diff f) (fun k => bound (k+1))
    have sq : 0 ≤ mass w n (diff f) * mass w n (diff f) := by
      by_cases h : 0 ≤ mass w n (diff f)
      · exact Rat.mul_nonneg h h
      have u : 0 ≤ -mass w n (diff f) := by grind
      have := Rat.mul_nonneg u u; grind
    have nonneg := Rat.mul_nonneg (show 0 ≤ shift l 0 + c by
      have := bound 1; unfold shift; grind) sq
    have lower := Rat.mul_nonneg lo (show 0 ≤ kernel w n (shift l) (diff f) (diff f) +
      c * (1+w)^n * norm w n (diff f) by grind)
    have eq : norm w n (avg w f) + w * norm w n (diff f) =
        (1+w)*norm w (n+1) f := energy w n (headAt f false) (headAt f true)
    have mul := congrArg (fun x : Rat => c * (1+w)^n * x) eq
    rw [kernel,mass,Rat.pow_succ]
    grind


theorem biased (w : Rat) (n : Nat) (l : Seq) (f : Fn)
    (lo : 0 ≤ w) (bound : ∀ k, -w*w*w ≤ l k)
    (first : l 0 = 1+3*w+3*w*w)
    (recurrence : ∀ k, w*w*w*l k + 3*w*w*l (k+1) + 3*w*l (k+2) + l (k+3) = 0)
    (ok : ∀ x : Word, x.length = n → f x = 0 ∨ f x = 1)
    (cross : ∀ x y : Word, x.length = n → y.length = n →
      f x ≠ 0 → f y ≠ 0 → 3 ≤ common x y) :
    (1+w)^3 * mass w n f ≤ w^3 * (1+w)^n := by
  have v : vanish w 3 l := by
    change ∀ k, both w (both w (both w l)) k = 0
    intro k
    have := recurrence k
    simp only [both]
    grind
  have z := orthogonal w n 3 l f f v cross
  have e := positive w (w*w*w) n l f lo (by intro k; have := bound k; grind)
  rw [binary w n f ok, z, first] at e
  have c := Rat.pow_nonneg (n := n) (show 0 ≤ 1+w by grind)
  have a := Rat.pow_nonneg (n := 3) lo
  have b := Rat.pow_nonneg (n := 3) (show 0 ≤ 1+w by grind)
  apply Classical.byContradiction; intro no
  have mp : 0 < mass w n f := by
    by_cases h : 0 < mass w n f
    · exact h
    have := Rat.mul_nonneg b (show 0 ≤ -mass w n f by grind)
    have := Rat.mul_nonneg a c
    grind
  have := Rat.mul_pos mp (show 0 < (1+w)^3 * mass w n f - w^3 * (1+w)^n by grind)
  grind

end LinearMatroid.CrossRelease
