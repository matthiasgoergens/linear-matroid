import LinearMatroid.MaskPrices
import LinearMatroid.LaminarScreen

/-! Splitting two complementary greedy answers by one common ideal.
Changed endpoints are paired immediately, never passed to a child. -/
namespace LinearMatroid.IdealSplit
open Classical InversionMatch Freeze
variable {α : Type} {M : Rank α} {p q u v : Order α} {A : Mask α}

def Promote (A : Mask α) (p u : Order α) :=
  ∀ x y, p.pos x < p.pos y → u.pos y < u.pos x → ¬ A x ∧ A y

theorem cross (a : Promote A p u) {x y : α} (e : paired M p u x y) :
    ¬ A x ∧ A y :=
  a x y (inversion e).1 (inversion e).2

theorem move (a : Promote A p u) (x : α) :
    (A x → win M p x → win M u x) ∧ (¬ A x → win M u x → win M p x) := by
  constructor
  · intro hx w
    apply Classical.byContradiction
    intro h
    obtain ⟨y,e,_⟩ := matching w h
    exact (cross a e).1 hx
  · intro hx w
    apply Classical.byContradiction
    intro h
    obtain ⟨y,e,_⟩ := matching w h
    exact hx (cross a (reversePair e)).2

def link (M : Rank α) (p q u v : Order α) (x y : α) :=
  paired M p u x y ∨ paired M q v x y

theorem split (comp : ∀ z, win M q z ↔ ¬win M p z)
    (a : Promote A p u) (b : Promote A q v) (x : α) :
    (¬win M u x ∧ ¬win M v x → ∃ y, link M p q u v x y ∧ ∀ z, link M p q u v x z → z = y) ∧
    (win M u x ∧ win M v x → ∃ y, link M p q u v y x ∧ ∀ z, link M p q u v z x → z = y) ∧
    ((win M u x ↔ ¬win M v x) → (win M u x ↔ win M p x)) := by
  have c := comp x
  have m := move (M := M) a x
  have n := move (M := M) b x
  refine ⟨?_,?_,by grind⟩
  · rintro ⟨hu,hv⟩
    by_cases h : win M p x
    · obtain ⟨y,e,f⟩ := matching h hu
      exact ⟨y,.inl e,fun z t => (f z (t.resolve_right fun r => c.mp r.1.1 h)).symm⟩
    obtain ⟨y,e,f⟩ := matching (c.mpr h) hv
    exact ⟨y,.inr e,fun z t => (f z (t.resolve_left fun r => h r.1.1)).symm⟩
  · rintro ⟨hu,hv⟩
    by_cases h : win M p x
    · obtain ⟨y,e,f⟩ := matching hv (show ¬win M q x from fun w => c.mp w h)
      exact ⟨y,.inr (reversePair e),fun z t =>
        (f z (reversePair (t.resolve_left fun r => r.2.1.2 h))).symm⟩
    obtain ⟨y,e,f⟩ := matching hu h
    exact ⟨y,.inl (reversePair e),fun z t =>
      (f z (reversePair (t.resolve_right fun r => r.2.1.2 (c.mpr h)))).symm⟩

theorem endpoints (comp : ∀ z, win M q z ↔ ¬win M p z)
    (a : Promote A p u) (b : Promote A q v) {x y : α}
    (e : link M p q u v x y) :
    ¬ A x ∧ A y ∧ ¬win M u x ∧ ¬win M v x ∧ win M u y ∧ win M v y ∧
      (win M p x ↔ ¬win M p y) := by
  have c := comp x
  have d := comp y
  have ma := move (M := M) a x
  have mb := move (M := M) b x
  have na := move (M := M) a y
  have nb := move (M := M) b y
  rcases e with e|e
  · have := cross a e
    unfold paired at e
    grind
  · have := cross b e
    unfold paired at e
    grind

/-- Rank charge for a second mask B. The promotion split is followed
by contracting common gains G inside A and deleting losses outside.
The four rank arguments use the original ground set. -/
theorem ranks (M : Rank α) (xs : List α) (full : ∀ z, z ∈ xs)
    (A B G L R : Mask α)
    (inside : Sub G A) (left : Sub L (fun x => A x ∧ B x)) (right : Sub R B) :
    M.r (join G L) + M.r (join A R) + M.r (fun x => G x ∧ B x) ≤
      M.r B + M.r A + M.r G := by
  let I := fun x => G x ∧ B x
  let J := fun x => A x ∧ B x
  have h := dr M xs full (show Sub I G from fun _ v => v.1) L
  have k := dr M xs full (show Sub J A from fun _ v => v.1) R
  have l := LaminarScreen.rankMono M xs full (show Sub (join I L) J from
    fun x v => v.elim (fun i => ⟨inside x i.1,i.2⟩) (left x))
  have r := LaminarScreen.rankMono M xs full (show Sub (join J R) B from
    fun x v => v.elim And.right (right x))
  change _ + M.r I ≤ _
  omega

/-- Combined slack after fixing gains and losses, in a second mask. -/
theorem slack (rank left right n nl nr g l : Nat)
    (ranks : left + right + g ≤ rank)
    (labels : nl + nr + g + l = n) :
    2*left + 2*right + n + g ≤ 2*rank + nl + nr + l := by omega

/-- A count layer uses a split on the complement. For connectivity
lambda, the paired charge is at most twice lambda. -/
theorem complement (r a b n nb : Nat) (balance : n = 2*r)
    (fits : n - nb ≤ 2*a) :
    2*b + 2*r ≤ 2*(a+b) + nb := by omega

/-- The tested mask and its complement split the parent. The rank
gap of the tested mask pays for all pairs on the complement split. -/
theorem refund (r a b n nb child : Nat) (balance : n = 2*r)
    (fits : n - nb ≤ 2*a) (rankAfter : child + b ≤ r) :
    2*b + 2*child ≤ 2*a + nb := by omega

/-- One dyadic step. B bounds the current total slack, h is the
number of levels, and j/t bounds the cost of a separating list per
unit slack. Use width t/(2hj). Quantities are in scaled units. -/
theorem step (S B h j grid other next : Rat)
    (pos : 0 ≤ j)
    (current : S ≤ 2*B)
    (sorted : grid ≤ 2*h*j*S) (mesh : other ≤ j*S)
    (growth : h*(next-S) ≤ B) (hpos : 0 ≤ h) :
    grid + other ≤ (4*h+2)*j*B ∧ h*next ≤ h*S+B := by
  have a := Rat.mul_nonneg pos (show 0 ≤ 2*B-S by grind)
  have b := Rat.mul_nonneg hpos a
  grind

/-- Charge all stages together without compounding the drift. -/
theorem rounds (B H J : Rat) (bp : 0 ≤ B) (hp : 0 < H)
    (S C : Nat → Rat) (start : S 0 ≤ B) (zero : C 0 = 0)
    (cost : ∀ i, S i ≤ 2*B →
        C (i+1) ≤ C i + J ∧ H*S (i+1) ≤ H*S i + B)
    (n : Nat) (size : (n : Rat) ≤ H) :
    C n ≤ n*J ∧ H*S n ≤ H*B+n*B := by
  induction n with
  | zero =>
    have := Rat.mul_nonneg (show 0 ≤ H by grind) (show 0 ≤ B-S 0 by grind)
    simp only [show ((0 : Nat) : Rat) = 0 by decide]
    grind
  | succ n ih =>
    simp only [Rat.natCast_add,show ((1 : Nat) : Rat) = 1 by decide] at size ⊢
    obtain ⟨a,b⟩ := ih (by grind)
    have := Rat.mul_nonneg (show 0 ≤ H-(n:Rat) by grind) bp
    have f : S n ≤ 2*B := by
      apply Classical.byContradiction
      intro no
      have := Rat.mul_pos hp (show 0 < S n-2*B by grind)
      grind
    obtain ⟨c,d⟩ := cost n f
    grind

end LinearMatroid.IdealSplit
