import LinearMatroid.DelayPacks

namespace LinearMatroid.DelayPacks
variable {α : Type}

def Cross (s : Stage α) (y : α) (p : Nat) :=
  s.oldKey y < p ∧ p ≤ s.newKey y

theorem onePack (s : Stage α) {y z : α} {p : Nat}
    (b : s.block y = s.block z) (a : Cross s y p) (c : Cross s z p) :
    s.newKey y = s.newKey z := by
  rcases Nat.lt_trichotomy (s.newKey y) (s.newKey z) with h|h|h
  · exact False.elim ((Nat.not_lt_of_ge a.2) (Nat.lt_trans (s.separate y z b h) c.1))
  · exact h
  · exact False.elim ((Nat.not_lt_of_ge c.2) (Nat.lt_trans (s.separate z y b.symm h) a.1))

/-- Inside each block the final scan respects strict input key order. -/
inductive Trace (final : Rel α) : (α → Nat) → (α → Nat) → List (Stage α) → Prop
  | nil (u) : Trace final u u []
  | cons {v ss} (s : Stage α)
      (localScan : ∀ x y, final x y → s.block x = s.block y → s.oldKey x ≤ s.oldKey y)
      (tail : Trace final s.newKey v ss) :
      Trace final s.oldKey v (s :: ss)

theorem firstCross {final : Rel α} {u v : α → Nat} {ss : List (Stage α)}
    (t : Trace final u v ss) {x y : α} {p : Nat} (edge : final x y)
    (low : u y < p) (high : p ≤ u x) (finish : p ≤ v y) :
    ∃ s ∈ ss, s.block x ≠ s.block y ∧ Cross s y p := by
  induction t with
  | nil => omega
  | cons s localScan _ ih =>
    by_cases h : p ≤ s.newKey y
    · refine ⟨s, List.mem_cons_self, ?_, low, h⟩
      intro b
      have := localScan x y edge b
      omega
    · obtain ⟨a,ha,hb⟩ := ih (by omega) (Nat.le_trans high (s.delay x)) finish
      exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩

def BadMax (E : Rel α) (w : α → Nat) (x y : α) :=
  E x y ∧ w y < w x ∧ ∀ z, E z y → w z ≤ w x

theorem orderedTriangle (s : Stage α) (E : Rel α) (w : α → Nat)
    (n : Nat) (x y : Fin n → α)
    (bad : ∀ i, BadMax E w (x i) (y i))
    (jump : ∀ i, Cross s (y i) (w (x i)))
    (ordered : ∀ i j, i < j → s.block (y i) = s.block (y j) ∧
      s.newKey (y i) < s.newKey (y j)) :
    ∀ i j, i < j → w (x i) < w (x j) ∧ ¬ E (x j) (y i) := by
  intro i j lt
  obtain ⟨b,h⟩ := ordered i j lt
  have inc := Nat.lt_of_le_of_lt (jump i).2
    (Nat.lt_trans (s.separate _ _ b h) (jump j).1)
  exact ⟨inc, fun e => Nat.not_lt_of_ge ((bad i).2.2 _ e) inc⟩

theorem blockerLoses (M : Rank α) {E : Rel α} {w : α → Nat} {x y : α}
    (inj : ∀ a b, w a = w b → a = b) (bad : BadMax E w x y)
    (span : let S := add y (fun z => E z y ∧ z ≠ x)
            M.r (add x S) ≤ M.r S) :
    M.r (add x (fun z => w z < w x)) ≤ M.r (fun z => w z < w x) := by
  apply Nat.le_of_not_lt
  intro win
  apply Nat.not_lt_of_ge span
  refine Rank.smaller ?_ win
  intro z hz
  rcases hz with rfl | ⟨e,ne⟩
  · exact bad.2.1
  · exact Nat.lt_of_le_of_ne (bad.2.2 z e) (fun h => ne (inj _ _ h))

end LinearMatroid.DelayPacks
