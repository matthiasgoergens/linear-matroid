import LinearMatroid.UnsortedAnchors

/-! True-input preparation via a lower bound on sampled predecessor keys. -/
namespace LinearMatroid.TrueWindow
open ChainRange RangeUnion AnchorRounds BatchDistance UnsortedAnchors WitnessAnchors Classical
noncomputable section
variable {α : Type} {p : Rel α} {a d : α → Nat} {n : Nat} {xs : List α}

/-- Unobserved strengthening used only in the analysis. -/
def guard (p : Rel α) (a f : α → Nat) : Rel α :=
  fun x y => p x y ∨ a x < f y

def miss (p : Rel α) (a f : α → Nat) (S : Mask α) (y : α) :=
  0 < f y ∧ ∀ x, (x = y ∨ p x y) → f y ≤ a x → ¬S x

def radius (M : Rank α) (p : Rel α) (a f : α → Nat) (xs : List α) (R : Nat) :=
  ∀ v, Ext (guard p a f) v → gains M (earlier a) v xs ≤ R

theorem corrected (T : Input p n d) (f b : α → Nat)
    (lo : ∀ x, f x ≤ a x) (hi : ∀ x, b x ≤ a x)
    (mf : ∀ x y, p x y → f x ≤ f y) (mb : ∀ x y, p x y → b x ≤ b y) :
    Ext (guard p a f) (earlier (key n d (fun x => max (f x) (b x)))) := by
  let u := fun x => max (f x) (b x)
  refine ⟨⟨fun _ => Nat.lt_irrefl _,fun r s => Nat.lt_trans r s⟩,?_,?_⟩
  · intro x y ne
    change key n d u x < key n d u y ∨ key n d u y < key n d u x
    have l : u x < u y → key n d u x < key n d u y := fun h => lex h (T.lim x)
    have r : u y < u x → key n d u y < key n d u x := fun h => lex h (T.lim y)
    by_cases e : u x = u y
    · have v : d x ≠ d y := fun e => ne (T.inj x y e)
      unfold key; rw [e]; omega
    omega
  intro x y h
  change key n d u x < key n d u y
  rcases h with h|h
  · have m : u x ≤ u y := by
      have := mf x y h
      have := mb x y h
      unfold u; omega
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n m) (T.ord x y h)
  have m : u x < u y := by
    have := lo x
    have := hi x
    unfold u; omega
  exact lex m (T.lim x)

theorem predict (full : ∀ x, x ∈ xs) (s : Strict p) (A : Input p n a)
    (T : Input p n d) (M : Rank α) (S : Mask α) (f : α → Nat)
    (lo : ∀ x, f x ≤ a x) (mf : ∀ x y, p x y → f x ≤ f y)
    {R : Nat} (bound : radius M p a f xs R) :
    gains M (earlier a) (earlier (key n d (slot p xs S a))) xs ≤
      R + sizeOfMask (miss p a f S) xs := by
  let b := slot p xs S a
  let c := fun x => max (f x) (b x)
  let u := earlier (key n d c)
  let v := earlier (key n d b)
  obtain ⟨mb,hi,_⟩ := rounding full s A S
  have good : Ext (guard p a f) u := corrected T f b lo hi mf mb
  have extra (x) (w : win M v x) (l : ¬win M u x) : miss p a f S x := by
    have e : b x < f x := by
      apply Nat.lt_of_not_ge; intro h
      apply l
      refine Rank.smaller ?_ w
      intro y hy
      have le : key n d b y ≤ key n d c y :=
        Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_max_right _ _)) _
      have eq : c x = b x := Nat.max_eq_right h
      change key n d c y < key n d c x at hy
      unfold key at hy; rw [eq] at hy
      exact Nat.lt_of_le_of_lt le hy
    refine ⟨by omega,?_⟩
    intro z hz high sz
    have le : a z ≤ b x := (maximumKey full S a x).1 z ⟨sz,hz⟩
    omega
  have tail (l : List α) : gains M u v l ≤ sizeOfMask (miss p a f S) l := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have := extra x
      simp only [gains,sizeOfMask,tally] at *
      grind
  exact Nat.le_trans (triangle M (earlier a) u v xs) (Nat.add_le_add (bound u good) (tail xs))

def recent (p : Rel α) (a : α → Nat) (y : α) (t : Nat) : Mask α :=
  fun z => (z = y ∨ p z y) ∧ t ≤ a z

def enough (p : Rel α) (a : α → Nat) (xs : List α) (k : Nat) : Rel α :=
  fun x y => (x = y ∨ p x y) ∧ k ≤ sizeOfMask (recent p a y (a x)) xs

def floorKey (p : Rel α) (a : α → Nat) (xs : List α) (k : Nat) (y : α) :=
  push (enough p a xs k) (fun _ => 0) a y xs

theorem floorSpec (full : ∀ z, z ∈ xs) (s : Strict p) (A : Input p n a) (k : Nat) :
    let f := floorKey p a xs k
    (∀ x, f x ≤ a x) ∧ (∀ x y, p x y → f x ≤ f y) ∧
    (∀ y, 0 < f y → k ≤ sizeOfMask (recent p a y (f y)) xs) := by
  let f := floorKey p a xs k
  have top (y) : f y = 0 ∨ ∃ x, enough p a xs k x y ∧ f y = a x :=
    (spec (enough p a xs k) (fun _ => 0) a y xs).2.2
  refine ⟨?_,?_,?_⟩
  · intro y
    change f y ≤ a y
    rcases top y with h|⟨x,⟨r,_⟩,e⟩
    · omega
    have := A.ord x y
    grind
  · intro y z yz
    change f y ≤ f z
    rcases top y with h|⟨x,⟨r,m⟩,e⟩
    · omega
    have lift (w) (h : w = y ∨ p w y) : p w z :=
      h.elim (fun eq => eq.symm ▸ yz) (fun u => s.tr u yz)
    have le (l : List α) :
        sizeOfMask (recent p a y (a x)) l ≤ sizeOfMask (recent p a z (a x)) l := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons w l ih =>
        have := lift w
        simp only [sizeOfMask,tally,recent] at *
        grind
    rw [e]
    exact (spec (enough p a xs k) (fun _ => 0) a z xs).2.1 x (full x)
      ⟨.inr (lift x r),Nat.le_trans m (le xs)⟩
  intro y h
  change 0 < f y at h
  change k ≤ sizeOfMask (recent p a y (f y)) xs
  rcases top y with z|⟨x,⟨_,m⟩,e⟩
  · omega
  rw [e]; exact m

end
end LinearMatroid.TrueWindow
