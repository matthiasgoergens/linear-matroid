import LinearMatroid.SwapQueries

/-! Several packet errors witnessed simultaneously by one priority order. -/
namespace LinearMatroid.PacketSplice
open SwapComponents
variable {α : Type} {M : Rank α} {p : α → α → Prop}

/-- Sort by a time and a bounded public tie-breaker. -/
def key (n : Nat) (id t : α → Nat) (x : α) := t x * n + id x

theorem lt {n : Nat} {id : α → Nat} (cap : ∀ z, id z < n)
    (t : α → Nat) (x y : α) :
    key n id t x < key n id t y ↔
      t x < t y ∨ (t x = t y ∧ id x < id y) := by
  have step (a b : Nat) (h : a < b) : a*n+n ≤ b*n := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right n h
  have := cap x
  have := cap y
  unfold key
  rcases Nat.lt_trichotomy (t x) (t y) with h|h|h
  · have := step _ _ h
    omega
  · rw [h]; omega
  · have := step _ _ h
    omega

theorem legal {n : Nat} {id : α → Nat} (cap : ∀ z, id z < n)
    (base : valid p id) (t : α → Nat) (mono : ∀ x y, p x y → t x ≤ t y) :
    valid p (key n id t) := by
  constructor
  · intro x y e
    have a := mt (lt cap t x y).mpr (Nat.not_lt.mpr (Nat.le_of_eq e.symm))
    have b := mt (lt cap t y x).mpr (Nat.not_lt.mpr (Nat.le_of_eq e))
    exact base.1 x y (by omega)
  · intro x y h
    have := mono x y h
    have := base.2 x y h
    rw [lt cap]
    omega

/-- Raise every selected target x to its actual time and propagate
increases to successors. A protected donor y stays at proxy time.
All such transfers therefore hold in the very same order. -/
theorem simultaneous {n : Nat} {id w t s : α → Nat}
    (cap : ∀ z, id z < n) (low : ∀ z, t z ≤ s z) (high : ∀ z, s z ≤ w z)
    (x y : α) (raised : s x = w x) (kept : s y = t y)
    (sep : w x < t y) (lost : ¬win M w x) (won : win M (key n id t) y) :
    key n id s x < key n id s y ∧ ¬win M (key n id s) x ∧ win M (key n id s) y := by
  refine ⟨(lt cap s x y).mpr (.inl (by omega)), ?_, ?_⟩
  · intro yes
    apply lost
    refine Rank.smaller (B := fun z => key n id s z < key n id s x) ?_ yes
    intro z hz
    have := high z
    exact (lt cap s z x).mpr (.inl (by omega))
  · refine Rank.smaller (B := fun z => key n id t z < key n id t y) ?_ won
    intro z hz
    have := low z
    rw [lt cap] at hz ⊢
    omega

end LinearMatroid.PacketSplice

namespace LinearMatroid.PacketSplice
open Classical
variable {α : Type}

noncomputable def liftTime (p : α → α → Prop) (w t : α → Nat)
    (xs : List α) (z : α) : Nat :=
  match xs with
  | [] => t z
  | x :: rest => max (if x = z ∨ p x z then w x else 0) (liftTime p w t rest z)

theorem bounds (p : α → α → Prop) (w t : α → Nat) (xs : List α) (z : α) :
    t z ≤ liftTime p w t xs z ∧
    ∀ x ∈ xs, x = z ∨ p x z → w x ≤ liftTime p w t xs z := by
  induction xs with
  | nil => simp [liftTime]
  | cons a xs ih =>
    rw [liftTime]
    constructor
    · exact Nat.le_trans ih.1 (Nat.le_max_right _ _)
    · intro x m e
      rcases List.mem_cons.mp m with rfl|h
      · rw [ite_eq_left e]; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih.2 x h e) (Nat.le_max_right _ _)

theorem upper (p : α → α → Prop) (w t : α → Nat) (xs : List α) (z : α)
    (k : Nat) (h : t z ≤ k) (safe : ∀ x ∈ xs, x = z ∨ p x z → w x ≤ k) :
    liftTime p w t xs z ≤ k := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    rw [liftTime]
    have := safe a (by simp)
    specialize ih (fun x m => safe x (by simp [m]))
    split
    next e => have := this e; omega
    next => omega

theorem monotone (p : α → α → Prop) (w t : α → Nat) (xs : List α)
    (tr : ∀ a b c, p a b → p b c → p a c)
    (mono : ∀ a b, p a b → t a ≤ t b) (a b : α) (e : p a b) :
    liftTime p w t xs a ≤ liftTime p w t xs b := by
  obtain ⟨h,g⟩ := bounds p w t xs b
  apply upper _ _ _ _ _ _ (Nat.le_trans (mono a b e) h)
  intro x m f
  apply g x m
  exact Or.inr (f.elim (fun eq => eq.symm ▸ e) (fun q => tr x a b q e))

/-- A packet prefix cannot include the later winner without including
the earlier loser. At least one endpoint is an exception. -/
theorem exception {x y : α} {f : α → Prop} (h : f y → f x) :
    f x ∨ ¬f y := by grind

/-- Keep exactly the paid targets and pad to the original rank. -/
theorem error {r marked fee wrong missed colours e : Nat}
    (volume : r ≤ marked + fee) (bad : wrong ≤ colours*e)
    (pad : missed + marked ≤ r + wrong) :
    missed ≤ fee + colours*e := by omega

end LinearMatroid.PacketSplice

namespace LinearMatroid.PacketSplice
open SwapComponents
variable {α : Type} {Q L : Rank α} {p : α → α → Prop}

/-- Use a single splice with different endpoint matroids. -/
theorem guarded {n : Nat} {id w t : α → Nat}
    (cap : ∀ z, id z < n) (base : valid p id)
    (actual : valid p w) (tr : ∀ a b c, p a b → p b c → p a c)
    (high : ∀ z, t z ≤ w z) (mono : ∀ a b, p a b → t a ≤ t b)
    (x y : α) (sep : w x < t y)
    (packet : ∀ u, valid p u → u x < u y → win Q u y → win L u x)
    (won : win Q (key n id t) y) : win L w x := by
  let s := liftTime p w t [x]
  have lower (z : α) : t z ≤ s z := (bounds p w t [x] z).1
  have upperW (z : α) : s z ≤ w z := by
    apply upper _ _ _ _ _ _ (high z)
    intro a _ e
    exact e.elim (fun h => Nat.le_of_eq (congrArg w h)) (fun h => Nat.le_of_lt (actual.2 _ _ h))
  have atX : s x = w x :=
    Nat.le_antisymm (upperW x) ((bounds p w t [x] x).2 x (by simp) (.inl rfl))
  have atY : s y = t y := by
    refine Nat.le_antisymm (upper _ _ _ _ _ _ (Nat.le_refl _) ?_) (lower y)
    intro a m _
    rw [List.mem_singleton.mp m]
    exact Nat.le_of_lt sep
  have validS := legal cap base s (monotone p w t [x] tr mono)
  have earlier := (lt cap s x y).mpr (.inl (by omega))
  have yes : win Q (key n id s) y := by
    refine Rank.smaller (B := fun z => key n id t z < key n id t y) ?_ won
    intro z hz
    have := lower z
    rw [lt cap] at hz ⊢
    omega
  refine Rank.smaller (B := fun z => key n id s z < key n id s x) ?_
    (packet _ validS earlier yes)
  intro z hz
  have := upperW z
  exact (lt cap s z x).mpr (.inl (by omega))

end LinearMatroid.PacketSplice

namespace LinearMatroid.PacketSplice

/-- Primal and dual transfers miss at most one first chunk per packet
on top of the endpoint gap. Half-sample each correction matroid. -/
theorem savings {n q l g f c d work rank : Nat}
    (gap : q+g=l) (primal : q ≤ c+f) (dual : n ≤ l+d+f)
    (volume : work+c+d=2*n) (ranks : rank+c+d+q=n+l) :
    work+4*rank ≤ n+9*g+10*f := by omega

end LinearMatroid.PacketSplice

namespace LinearMatroid.PacketSplice
/-- The overlap is in neither sample ground. It must enter the
residual directly, and is contained in the endpoint difference. -/
theorem residual {n g f work rank overlap : Nat}
    (h : work+4*rank ≤ n+9*g+10*f) (inc : overlap ≤ g) :
    work+4*rank+2*overlap ≤ n+11*g+10*f := by omega
end LinearMatroid.PacketSplice
