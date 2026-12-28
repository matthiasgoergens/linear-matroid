import LinearMatroid.PairedProbe

/-! Directional persistence for online public comparisons. -/
namespace LinearMatroid.MovingCut
open PosetCut
variable {α : Type}

/-- A new derived successor can never undercut all the old successors.
The earlier direct edge persists at both times. -/
theorem source (P Q D : α → α → Prop) (t : α → Nat)
    (grow : ∀ i j, P i j → Q i j)
    (trans : ∀ i j k, Q i j → Q j k → Q i k)
    (forward : ∀ i j, Q i j → t i < t j)
    (i j : α) (arc : residual Q D i j) :
    ∃ k, residual P D i k ∧ residual Q D i k ∧ t k ≤ t j := by
  rcases arc with ⟨off, d | ⟨k,d,e⟩⟩
  · exact ⟨j, ⟨fun p => off (grow i j p), .inl d⟩, ⟨off,.inl d⟩, Nat.le_refl _⟩
  have nk : ¬ Q i k := fun p => off (trans i k j p e)
  exact ⟨k, ⟨fun p => nk (grow i k p),.inl d⟩, ⟨nk,.inl d⟩,
    Nat.le_of_lt (forward k j e)⟩

theorem upperPersists (P Q D : α → α → Prop) (t : α → Nat)
    (grow : ∀ i j, P i j → Q i j)
    (trans : ∀ i j k, Q i j → Q j k → Q i k)
    (forward : ∀ i j, Q i j → t i < t j)
    (i : α) (u : Nat) (safe : ∀ k, residual P D i k → u ≤ t k) :
    ∀ j, residual Q D i j → u ≤ t j := by
  intro j e
  obtain ⟨k,a,_,h⟩ := source P Q D t grow trans forward i j e
  exact Nat.le_trans (safe k a) h

/-- A changed incoming column requires a new public predecessor.
The shift of a whole column counts once. -/
theorem incoming (P Q D : α → α → Prop)
    (grow : ∀ i j, P i j → Q i j)
    (i j : α) (new : residual Q D i j) (old : ¬ residual P D i j) :
    ∃ k, D i k ∧ Q k j ∧ ¬ P k j := by
  have np : ¬ P i j := fun p => new.1 (grow i j p)
  rcases new.2 with d | ⟨k,d,e⟩
  · exact False.elim (old ⟨np,.inl d⟩)
  exact ⟨k,d,e,fun p => old ⟨np,.inr ⟨k,d,p⟩⟩⟩

/-- The later freeze owns a target for an arc present in its column.
With numerical boundaries, equality already separates the slots. -/
theorem overlap (u l oldU oldL lowTarget highTarget : Nat)
    (nestedU : u ≤ oldU) (nestedL : oldL ≤ l)
    (owner : oldU ≤ lowTarget ∨ highTarget ≤ oldL)
    (openPair : l < u) : l < lowTarget ∨ highTarget < u := by omega

/-- A derived incoming edge may have both endpoints on the same
side. In this case its middle key is an opposite-side predictor. -/
theorem proxy (P D : α → α → Prop) (t : α → Nat) (C : α → Bool)
    (cross : ∀ i j, D i j → C i ≠ C j)
    (dt : ∀ i j, D i j → t i < t j)
    (pt : ∀ i j, P i j → t i < t j)
    (i j : α) (arc : residual P D i j) (a : Nat) (inside : a < t i) :
    ∃ k, C k ≠ C j ∧ a < t k ∧ t k < t j ∧
      (D k j ∨ (∃ z, D k z ∧ P z j) ∨ (∃ z, D z k ∧ P k j)) := by
  rcases arc.2 with e | ⟨z,e,p⟩
  · exact ⟨i,cross i j e,inside,dt i j e,.inl e⟩
  by_cases h : C i = C j
  · have ne := cross i z e
    rw [h] at ne
    exact ⟨z,Ne.symm ne,Nat.lt_trans inside (dt i z e),pt z j p,
      .inr (.inr ⟨i,e,p⟩)⟩
  exact ⟨i,h,inside,Nat.lt_trans (dt i z e) (pt z j p),.inr (.inl ⟨z,e,p⟩)⟩

/-- A scan witness carried by a single original arc survives filtering
if its original endpoints have different colours. -/
theorem survive (P D : α → α → Prop) (C : α → Bool) (i j k : α)
    (off : ¬ P i j) (d : D i k) (e : k = j ∨ P k j) (ne : C i ≠ C k) :
    residual P (fun a b => D a b ∧ C a ≠ C b) i j := by
  refine ⟨off, ?_⟩
  rcases e with rfl | p
  · exact .inl ⟨d,ne⟩
  exact .inr ⟨k,⟨d,ne⟩,p⟩

/-- Two bits per search record the two freezes. One more bit per search
is the binary relative entropy loss. B includes all other initial
information, auxiliary costs and the linear tape lengths. -/
theorem budget (V F n changes bad h hits B : Nat)
    (both : V ≤ 2 * F)
    (cover : F ≤ bad + 4*n + 2*changes + h*hits)
    (info : 12*h*hits ≤ B + 3*V) :
    V ≤ 4*bad + 16*n + 8*changes + B := by
  rw [Nat.mul_assoc 12 h hits] at info
  omega

end LinearMatroid.MovingCut
