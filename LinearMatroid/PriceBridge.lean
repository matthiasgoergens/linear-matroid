import LinearMatroid.ChainJoin

/-! Comparing through hidden monotone prices. -/
namespace LinearMatroid.PriceBridge

/-- For a label on the low side take the last representative before
the price is crossed. Stop at the child of the final merge. -/
theorem bridge (a : Nat → Nat) (p H : Nat) (start : a 0 ≤ p) :
    ∃ j, j ≤ H ∧ a j ≤ p ∧ (j = H ∨ p < a (j+1)) := by
  induction H with
  | zero => exact ⟨0,(Nat.le_refl _),start,.inl rfl⟩
  | succ H ih =>
    by_cases h : a (H+1) ≤ p
    · exact ⟨_,(Nat.le_refl _),h,.inl rfl⟩
    obtain ⟨j,hj,u,v⟩ := ih
    exact ⟨j,by omega,u,.inr (by rcases v with e|e; subst j <;> omega; exact e)⟩

/-- A child representative at a crossing is later than every bridge
in the preceding blocks, except in the pack charged to the boundary. -/
theorem ordered (previous boundary price low child high : Nat)
    (past : previous ≤ boundary) (mono : boundary ≤ price)
    (hit : price < high) (member : low ≤ child)
    (safe : ¬(low ≤ boundary ∧ boundary < high)) :
    previous < child := by omega

/-- At a boundary discard at most one capacity of clients per node. -/
theorem discard (c t : Nat) (packs : List (Nat × Nat × Nat))
    (order : packs.Pairwise (fun x y => x.2.1 ≤ y.1))
    (size : ∀ x ∈ packs, x.2.2 ≤ t) :
    ChainJoin.bill c packs ≤ t := ChainJoin.single c t packs order size

variable {α : Type}

/-- Two bridge inequalities and a common sorted list certify an exchange. -/
theorem link (P : α → α → Prop) (w : α → Nat)
    (trans : ∀ a b c, P a b → P b c → P a c)
    (sound : ∀ a b, P a b → w a ≤ w b)
    (x y a b : α) (p q : Nat)
    (low : P x a) (high : P b y) (chain : P a b ∨ P b a)
    (l : w a ≤ p) (r : q < w b) (sep : p ≤ q) : P x y := by
  rcases chain with h|h
  · exact trans _ _ _ low (trans _ _ _ h high)
  · have := sound _ _ h
    omega

/-- Two adjacent cells of half the width still lie in at most two
adjacent old cells. -/
theorem adjacent (i j : Nat) (h : i ≤ j+1) : i/2 ≤ j/2+1 := by omega

/-- Insert a fresh certified list. Old labels are completely ordered
inside each cell and across each pair of neighbouring cells. -/
theorem insert (P Q : α → α → Prop) (cell : α → Nat)
    (live fresh : α → Prop)
    (keep : ∀ x y, P x y → Q x y)
    (old : ∀ x y, live x → live y → cell x ≤ cell y+1 → cell y ≤ cell x+1 →
      P x y ∨ P y x)
    (sorted : ∀ x y, fresh x → fresh y → Q x y ∨ Q y x)
    (merge : ∀ x y, fresh x → live y → cell x ≤ cell y+1 → cell y ≤ cell x+1 →
      Q x y ∨ Q y x)
    (x y : α) (hx : live x ∨ fresh x) (hy : live y ∨ fresh y)
    (a : cell x ≤ cell y+1) (b : cell y ≤ cell x+1) : Q x y ∨ Q y x := by
  rcases hx with h|h <;> rcases hy with g|g
  · exact (old x y h g a b).imp (keep x y) (keep y x)
  · exact (merge y x g h b a).symm
  · exact merge x y h g a b
  · exact sorted x y h g

/-- If nested pairs are listed from inner to outer, the largest
winner so far is a valid price for both endpoints of the last pair. -/
theorem peak (w : Nat → Nat) (y : Nat) (m : Nat)
    (ok : ∀ i ≤ m, w i < y) :
    ∃ p, (∀ i ≤ m, w i ≤ p) ∧ p < y ∧ ∃ j ≤ m, w j = p := by
  induction m with
  | zero => exact ⟨w 0,fun i h => by simp [Nat.eq_zero_of_le_zero h],ok 0 (Nat.le_refl _),0,(Nat.le_refl _),rfl⟩
  | succ m ih =>
    obtain ⟨p,h,_,j,hj,e⟩ := ih (fun i hi => ok i (by omega))
    have a := ok (m+1) (Nat.le_refl _)
    have b := ok j (by omega)
    refine ⟨max p (w (m+1)),?_,by omega,?_⟩
    · intro i hi
      by_cases t : i ≤ m
      · have := h i t
        omega
      · have : i = m+1 := by omega
        subst i
        omega
    · by_cases t : p ≤ w (m+1)
      · exact ⟨m+1,(Nat.le_refl _),by omega⟩
      · exact ⟨j,by omega,by omega⟩

end LinearMatroid.PriceBridge
