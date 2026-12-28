import LinearMatroid.GroupColours
import LinearMatroid.LinkPeel

/-! A moving common base for a partition of test releases. -/
namespace LinearMatroid.SmoothRelease
open Freeze LinkPeel
variable {α : Type}

/-- The middle case leaves a win even when the nominated row is
removed from the test. Neither independent guard may certify it. -/
theorem split (f : Mask α → Prop) (up : ∀ {X Y}, Sub X Y → f X → f Y)
    (A T R D E : Mask α)
    (win : f (join A T)) (miss : ¬ f (join (join A R) (join D E)))
    (localMiss : ∀ i, T i → ¬ f (add i A)) :
    (∀ i, T i → ¬ f (add i (join A R))) ∨
    (∃ i, T i ∧ f (add i (join A R)) ∧ ¬ D i ∧
      f (join (join A R) (eraseRow T i)) ∧ ¬ f (join (join A R) E)) ∨
    (∃ i, T i ∧ f (join (join A R) T) ∧
      ¬ f (eraseRow (join (join A R) T) i) ∧ ¬ f (add i A)) := by
  by_cases h : ∃ i, T i ∧ f (add i (join A R))
  · obtain ⟨i,t,n⟩ := h
    right
    have out : ¬ join A R i := fun m => miss (up (by
      intro y; simp [add,join]; unfold join at m; grind) n)
    by_cases w : f (eraseRow (join (join A R) T) i)
    · left
      refine ⟨i,t,n,?_,up ?_ w,?_⟩
      · intro di
        exact miss (up (by intro y; simp [add,join]; grind) n)
      · intro y; simp [join,eraseRow]; grind
      · exact fun u => miss (up (fun _ a => a.imp_right Or.inr) u)
    · exact .inr ⟨i,t,up (fun _ a => a.imp_left Or.inl) win,w,localMiss i t⟩
  · exact .inl fun i t n => h ⟨i,t,n⟩

/-- Couple all grid points by the same uniforms, conditional on the
same upper set and pivot. At most one grid point can charge a pivot. -/
theorem oneGrid (f : Mask α → Prop) (up : ∀ {X Y}, Sub X Y → f X → f Y)
    (i : α) (lower upper : Nat → Mask α)
    (sep : ∀ j k, j < k → Sub (upper j) (lower k))
    {j k : Nat}
    (a : f (add i (upper j)) ∧ ¬ f (add i (lower j)))
    (b : f (add i (upper k)) ∧ ¬ f (add i (lower k))) : j = k := by
  have s (l m : Nat) (h : l < m) : Sub (add i (upper l)) (add i (lower m)) :=
    fun y e => e.imp_right (sep l m h y)
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => a.2 (up (s k j h) b.1))
    (Nat.le_of_not_gt fun h => b.2 (up (s j k h) a.1))

theorem gap (a p : Rat) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    a + (1-a)*p ≤ a+p := by
  have := Rat.mul_nonneg ha hp
  grind

/-- A guard avoiding every one of d possible nominators. -/
theorem guard (b : Rat) (lo : 0 ≤ b) (hi : b ≤ 1) (d : Nat) :
    (1 + d*b) * (1-b)^d ≤ 1 := by
  induction d with
  | zero => simp; grind
  | succ d ih =>
    rw [show (↑(d+1):Rat) = (d:Rat)+1 by grind, Rat.pow_succ]
    have a : 0 ≤ (d : Rat) := by exact_mod_cast Nat.zero_le d
    have c := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (d:Rat)+1 by grind) lo) lo
    have h : (1 + ((d:Rat)+1)*b)*(1-b) ≤ 1 + d*b := by grind
    have v := Rat.mul_le_mul_of_nonneg_right h
      (Rat.pow_nonneg (n:=d) (show 0 ≤ 1-b by grind))
    grind

/-- Independent colours at density 1/t are disjoint in the coupling.
A winning colour with a losing complement excludes all others. -/
theorem oneColour (f : Mask α → Prop) (up : ∀ {X Y}, Sub X Y → f X → f Y)
    (R : Mask α) (colour : α → Nat) {i j : Nat}
    (h : f (fun y => R y ∧ colour y = i))
    (g : ¬ f (fun y => R y ∧ colour y ≠ j)) : i = j := by
  apply Classical.byContradiction
  intro ne
  exact g (up (X := fun y => R y ∧ colour y = i) (by intro y a; grind) h)

/-- Add the three case bounds after clearing their common denominator. -/
theorem bill (q b p a d e : Rat)
    (s : b*a ≤ 4*q*p*p)
    (m : b*d ≤ 5*q*p*p) (u : b*e ≤ q*p*p) :
    b*(a+d+e) ≤ 10*q*p*p := by
  grind

/-- Estimated pool counts cost one standard deviation. This is the
sum of the per-key second moment bounds at parameter t². -/
theorem smallPool (t n w err : Rat) (pos : 1 ≤ t)
    (pool : t*t*t*w ≤ 6*n)
    (var : 2*(t*t)*err ≤ (t*t)*(t*t)*w + t*n) :
    2*t*err ≤ 7*n := by
  have := Rat.mul_le_mul_of_nonneg_left pool (show 0 ≤ t by grind)
  apply Rat.le_of_mul_le_mul_left _ (show 0 < t by grind)
  grind

/-- Any release tree with one child covering each available row and
a two-row search at every leaf covers the whole short-witness union.
The masks are cumulative, so rows can persist through many levels. -/
def tree (B : Mask α) (f : Mask α → Prop) (reported : Prop) :
    Nat → Mask α → Prop
  | 0, S => ∀ J : List α, J.length ≤ 2 →
      f (fun y => S y ∨ y ∈ J) → reported
  | h+1, S => ∀ i, B i → ∃ T, Sub S T ∧ T i ∧ tree B f reported h T

theorem coverage (B : Mask α) (f : Mask α → Prop)
    (up : ∀ {X Y}, Sub X Y → f X → f Y) (reported : Prop)
    (h : Nat) (S : Mask α) (J : List α)
    (rows : ∀ i ∈ J, B i) (size : J.length ≤ h+2)
    (root : tree B f reported h S) (here : f S → reported)
    (win : f (fun y => S y ∨ y ∈ J)) : reported := by
  induction h generalizing S J with
  | zero => exact root J size win
  | succ h ih =>
    cases J with
    | nil => exact here (by simpa using win)
    | cons i rest =>
      obtain ⟨T,sub,inside,next⟩ := root i (rows i (by simp))
      have w : f (fun y => T y ∨ y ∈ rest) := by
        apply up _ win
        intro y a
        rcases a with old | mem
        · exact Or.inl (sub y old)
        rcases List.mem_cons.mp mem with rfl | m
        · exact Or.inl inside
        · exact Or.inr m
      -- A nonempty witness supplies a row even if the tail is empty.
      have follow (k : Nat) (U : Mask α) (r : tree B f reported k U)
          (u : f U) : reported := by
        induction k generalizing U with
        | zero => exact r [] (by simp) (by simpa using u)
        | succ k step =>
          obtain ⟨V,s,_,t⟩ := r i (rows i (by simp))
          exact step V t (up s u)
      exact ih T rest (fun y m => rows y (by simp [m])) (by simp at size; omega)
        next (follow h T next) w

end LinearMatroid.SmoothRelease
