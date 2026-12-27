import LinearMatroid.AdaptiveCharges

/-! Combine local adaptive plans with slots on a public hierarchy. -/
namespace LinearMatroid.HybridCharges
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation SelfWitness
  TwoSuspects TreeCharges WitnessCut AdaptiveCharges
noncomputable section
variable {α : Type} {S : Mask α} {N R A : α → α → Prop} {b c : Nat}

/-- Level one of T partitions rows into regions. Restrict the lower
tree to each region, then append the entire public hierarchy. -/
def graft (B T : Levels α) : Levels α where
  top := B.top + T.top
  near k x z := (k ≤ B.top → B.near k x z) ∧ T.near (max (k - B.top) 1) x z
  self _ _ := ⟨fun _ => B.self _ _, T.self _ _⟩
  swap _ _ _ h := ⟨fun e => B.swap _ _ _ (h.1 e), T.swap _ _ _ h.2⟩
  join _ _ _ _ h g := ⟨fun e => B.join _ _ _ _ (h.1 e) (g.1 e), T.join _ _ _ _ h.2 g.2⟩
  grow i j x z le h := ⟨fun e => B.grow i j x z le (h.1 (Nat.le_trans le e)),
    T.grow (max (i - B.top) 1) (max (j - B.top) 1) x z (by omega) h.2⟩
  base _ _ h := B.base _ _ (h.1 (Nat.zero_le _))

private def pair {β : Type} (f : Fin b → β) (g : Fin c → β) : Fin (b+c) → β :=
  Fin.addCases (motive := fun _ => β) f g

/-- Local slots must each serve just one region. Public slots may
serve any number of regions. Neither set of slots is duplicated. -/
def combine (t : Plan S N A b) (u : Plan S R A c)
    (region : ∀ i x z, t.block i x → t.block i z → u.L.near 1 x z)
    (positive : ∀ i, 1 ≤ u.level i) :
    Plan S (fun x y => N x y ∨ R x y) A (b+c) where
  L := graft t.L u.L
  col := pair t.col u.col
  block := pair t.block u.block
  level := pair t.level (fun i => t.L.top + u.level i)
  bound i := by
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [pair, Fin.addCases_left, graft]
      exact Nat.le_trans (t.bound a) (Nat.le_add_right _ _)
    · intro a
      simp only [pair, Fin.addCases_right, graft]
      exact Nat.add_le_add_left (u.bound a) _
  same i := by
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [pair, Fin.addCases_left, graft, Nat.sub_eq_zero_of_le (t.bound a)]
      exact fun x z h g => ⟨fun _ => t.same a x z h g, region a x z h g⟩
    · intro a
      simp only [pair, Fin.addCases_right, graft, Nat.add_sub_cancel_left]
      intro x z h g
      have := positive a
      exact ⟨fun e => by omega, u.L.grow (u.level a) _ _ _ (by omega) (u.same a x z h g)⟩
  eligible i := by
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [pair, Fin.addCases_left, graft]
      exact fun x z h g e => t.eligible a x z h g (e.1 (t.bound a))
    · intro a
      simp only [pair, Fin.addCases_right, graft, Nat.add_sub_cancel_left]
      intro x z h g e
      have := positive a
      exact u.eligible a x z h g (u.L.grow _ _ _ _ (by omega) e.2)
  cover x y s h := by
    rcases h with h | h
    · obtain ⟨i,d,f⟩ := t.cover x y s h
      exact ⟨Fin.castAdd c i, by simpa only [pair, Fin.addCases_left] using And.intro d f⟩
    · obtain ⟨i,d,f⟩ := u.cover x y s h
      exact ⟨Fin.natAdd b i, by simpa only [pair, Fin.addCases_right] using And.intro d f⟩

/-- Counts summed over equally likely scans. Good and bad count row
victims inside and outside the benchmark respectively. Slots counts
all slot victims. Use a row copies and d copies per slot. -/
theorem payment (a d k good bad slots capacity outside : Nat)
    (balance : d * slots = a * good + a * bad)
    (limited : a * good ≤ d * capacity) (lost : bad ≤ outside) :
    a * d * (good + k * slots) ≤
      d * d * capacity + a * d * k * capacity + a * a * k * outside := by
  calc
    _ = d * (a * good) + a * k * (d * slots) := by
      rw [Nat.mul_add, Nat.mul_comm a d]
      congr 1 <;> ac_rfl
    _ ≤ d * (d * capacity) + a * k * (d * capacity + a * outside) := by
      rw [balance]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ limited)
        (Nat.mul_le_mul_left _ (Nat.add_le_add limited (Nat.mul_le_mul_left a lost)))
    _ = _ := by
      rw [Nat.mul_add, ← Nat.add_assoc]
      congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl

end
end LinearMatroid.HybridCharges
