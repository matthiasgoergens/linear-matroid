import LinearMatroid.WitnessAnchors

/-! Round down to the latest sampled weak predecessor, preserving public ties. -/
namespace LinearMatroid.UnsortedAnchors
open ChainRange RangeUnion AnchorRounds BatchDistance WitnessAnchors Classical
noncomputable section
variable {α : Type} {p : Rel α} {a d : α → Nat} {n D : Nat} {xs : List α}

def eligible (p : Rel α) (S : Mask α) : Rel α :=
  fun x y => S x ∧ (x = y ∨ p x y)

def slot (p : Rel α) (xs : List α) (S : Mask α) (a : α → Nat) (y : α) :=
  push (eligible p S) (fun _ => 0) a y xs

theorem maximumKey (full : ∀ x, x ∈ xs) (S : Mask α) (a : α → Nat) (y : α) :
    (∀ x, eligible p S x y → a x ≤ slot p xs S a y) ∧
    (slot p xs S a y = 0 ∨ ∃ x, eligible p S x y ∧ slot p xs S a y = a x) := by
  obtain ⟨_,h,r⟩ := spec (eligible p S) (fun _ => 0) a y xs
  exact ⟨fun x u => h x (full x) u,r⟩

theorem rounding (full : ∀ x, x ∈ xs) (s : Strict p) (A : Input p n a)
    (S : Mask α) :
    (∀ x y, p x y → slot p xs S a x ≤ slot p xs S a y) ∧
    (∀ x, slot p xs S a x ≤ a x) ∧ (∀ x, S x → slot p xs S a x = a x) := by
  have le (x) : slot p xs S a x ≤ a x := by
    rcases (maximumKey (p := p) full S a x).2 with e|⟨z,⟨_,h⟩,e⟩
    · omega
    · have := A.ord z x; grind
  refine ⟨?_,le,fun x h => Nat.le_antisymm (le x)
    ((maximumKey full S a x).1 x ⟨h,.inl rfl⟩)⟩
  intro x y xy
  rcases (maximumKey (p := p) full S a x).2 with e|⟨z,⟨hz,h⟩,e⟩
  · omega
  · rw [e]
    exact (maximumKey full S a y).1 z ⟨hz,.inr (h.elim (fun eq => eq.symm ▸ xy)
      (fun r => s.tr r xy))⟩

theorem expand (A : Input p n a) (T : Input p n d) :
    Input p (n*n+n) (key n d a) ∧ earlier (key n d a) = earlier a := by
  have eq : earlier (key n d a) = earlier a := by
    funext x y
    apply propext
    constructor
    · intro h
      have l : a y < a x → key n d a y < key n d a x := fun e => lex e (T.lim y)
      have := A.inj x y
      unfold earlier at *; grind
    · exact fun h => lex h (T.lim x)
  refine ⟨⟨fun x y r => lex (A.ord x y r) (T.lim x),?_,?_⟩,eq⟩
  · intro x y e
    have lt : a x < a y → key n d a x < key n d a y := fun r => lex r (T.lim x)
    have gt : a y < a x → key n d a y < key n d a x := fun r => lex r (T.lim y)
    exact A.inj x y (by omega)
  · intro x; exact lex (A.lim x) (T.lim x)

theorem tieOrder (T : Input p n d) (f : α → Nat) :
    earlier (key (n*n+n) (key n d d) (key n d f)) = earlier (key n d f) := by
  have B := (expand T T).1
  funext x y
  have inj (h : key n d f x = key n d f y) : x = y := by
    have l : f x < f y → key n d f x < key n d f y := fun r => lex r (T.lim x)
    have r : f y < f x → key n d f y < key n d f x := fun r => lex r (T.lim y)
    have e : f x = f y := by omega
    unfold key at h; rw [e] at h
    exact T.inj x y (by omega)
  apply propext
  constructor
  · intro h
    have := inj
    have r : key n d f y < key n d f x →
        key (n*n+n) (key n d d) (key n d f) y < key (n*n+n) (key n d d) (key n d f) x :=
      fun e => lex e (B.lim y)
    unfold earlier at *; grind
  · exact fun h => lex h (B.lim x)

/-- The risk uses the fixed padded input order. No ordering of the sample is supplied. -/
theorem predict (full : ∀ x, x ∈ xs) (s : Strict p) (A : Input p n a)
    (pa : ∀ x, 0 < a x) (T : Input p n d) (M : Rank α) (bound : cap M p xs D)
    (S : Mask α) (k : Nat) :
    gains M (earlier a) (earlier (key n d (slot p xs S a))) xs ≤
      k*D + sizeOfMask (risk p k (key n d a) S) xs := by
  obtain ⟨mono,le,fix⟩ := rounding full s A S
  have oc : ordered p (key n d (slot p xs S a)) :=
    fun x y r => Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right n (mono x y r)) (T.ord x y r)
  have pos (x) : 0 < key n d a x := by
    have h : 0*n+0 < a x*n+d x := lex (pa x) (Nat.lt_of_le_of_lt (Nat.zero_le _) (T.lim x))
    simpa [key] using h
  have result := route full bound (expand A T).1 (expand T T).1 pos oc
    (fun x => Nat.add_le_add_right (Nat.mul_le_mul_right n (le x)) _)
    (S := S) (fun x h => by unfold key; rw [fix x h]) k
  rwa [(expand A T).2,tieOrder T] at result

end
end LinearMatroid.UnsortedAnchors
