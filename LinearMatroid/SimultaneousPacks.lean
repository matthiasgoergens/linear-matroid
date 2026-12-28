import LinearMatroid.Cover

/-! Two-sided pack compression for a graph chosen after the comparisons.
For the lower pass reverse the order and transpose the graph. -/
namespace LinearMatroid.SimultaneousPacks
variable {V : Type}

def exposed (edge : V → V → Prop) (active : Mask V) (next dst : V → Nat)
    (x : V) := ∃ y, active y ∧ edge x y ∧ dst y ≤ next x

theorem keep (edge : V → V → Prop) (active : Mask V) (next dst : V → Nat)
    {x y : V} (a : active y) (e : edge x y)
    (kept : ¬exposed edge active next dst x) : next x < dst y :=
  Nat.lt_of_not_ge fun h => kept ⟨y,a,e,h⟩

/-- Witnesses from exposed packs in one block with targets outside.
No later source can be joined to an earlier target. -/
theorem triangle (n : Nat) (x y : Fin n → V) (edge : V → V → Prop)
    (old next dst : V → Nat)
    (before : ∀ i j, edge (x j) (y i) → old (x j) < dst (y i))
    (bad : ∀ i, dst (y i) ≤ next (x i))
    (sorted : ∀ i j, i < j → next (x i) < old (x j)) :
    ∀ i j, i < j → ¬edge (x j) (y i) := by
  intro i j lt e
  exact Nat.not_lt_of_ge (bad i) (Nat.lt_trans (sorted i j lt) (before i j e))

theorem reverse {n : Nat} (x y : Fin n → V) (edge : V → V → Prop)
    (no : ∀ i j, i < j → ¬edge (x j) (y i)) :
    ∀ i j : Fin n, i < j → ¬edge (x i.rev) (y j.rev) := by
  intro i j h
  exact no j.rev i.rev (by simp [Fin.rev]; omega)

theorem certify (rel : V → V → Prop)
    (trans : ∀ a b c, rel a b → rel b c → rel a c)
    {x y u v : V} (src : rel x u) (dst : rel v y) (middle : rel u v) :
    rel x y := trans x v y (trans x u v src middle) dst

/-- Add later endpoints (either all sources or all targets) to the
first circuit minus its outsider. Each later endpoint escapes a
hyperplane containing everything inserted so far. -/
theorem escape (M : Rank V)
    (mono : ∀ A B, Sub A B → M.r A ≤ M.r B)
    (base node : Mask V) (z : Nat → V) (plane : Nat → Mask V) (n k : Nat)
    (contained : Sub base node) (inside : ∀ i < n, node (z i))
    (start : ∀ i < n, Sub base (plane i))
    (prior : ∀ i < n, ∀ j < i, plane i (z j))
    (out : ∀ i < n, M.r (plane i) < M.r (add (z i) (plane i)))
    (gap : M.r node ≤ M.r base + k) : n ≤ k := by
  let pre (i : Nat) : Mask V := fun a => base a ∨ ∃ j < i, a = z j
  have grows (i : Nat) (le : i ≤ n) : M.r base + i ≤ M.r (pre i) := by
    induction i with
    | zero => exact mono _ _ (fun _ h => .inl h)
    | succ i ih =>
      have lt : i < n := le
      have sub : Sub (pre i) (plane i) := by
        rintro a (h|⟨j,u,rfl⟩)
        · exact start i lt a h
        · exact prior i lt j u
      have inc := Rank.smaller sub (out i lt)
      have step : Sub (add (z i) (pre i)) (pre (i+1)) := by
        rintro a (rfl|h|⟨j,u,rfl⟩)
        · exact .inr ⟨i,by omega,rfl⟩
        · exact .inl h
        · exact .inr ⟨j,by omega,rfl⟩
      have := mono _ _ step
      specialize ih (by omega)
      omega
  have sub : Sub (pre n) node := by
    rintro a (h|⟨j,u,rfl⟩)
    · exact contained a h
    · exact inside j u
  have := mono _ _ sub
  specialize grows n (Nat.le_refl _)
  omega

theorem contractGap (r old new removed k : Nat)
    (cover : old ≤ r + k) (lift : new + removed ≤ old) :
    new ≤ r - removed + k := by omega

end LinearMatroid.SimultaneousPacks
