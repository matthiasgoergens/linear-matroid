import LinearMatroid.Cover

/-! Rank lemmas for suppressing paths in the first forest and
contracting old winners in the second. Smaller priorities go first. -/
namespace LinearMatroid.ProjectionCache
variable {α : Type}

def early (p : α → Nat) (x : α) : Mask α := fun y => p y < p x

def gain (M : Rank α) (A : Mask α) (x : α) := M.r A < M.r (add x A)

/-- In a path with no interior attachments, removing its worst edge
makes every other edge a bridge. The cut hypothesis suffices. -/
theorem suppress (M : Rank α) (p : α → Nat) (x worst : α)
    (later : p x < p worst)
    (cut : gain M (fun z => z ≠ x ∧ z ≠ worst) x) :
    gain M (early p x) x := by
  apply Rank.smaller _ cut
  intro z h
  unfold early at h
  grind

/-- Contracting a winner preserves all other greedy tests, even the
ones earlier in the order. -/
theorem contract (M : Rank α) (p : α → Nat) (x y : α)
    (distinct : p x ≠ p y) (win : gain M (early p y) y) :
    gain M (add y (early p x)) x ↔ gain M (early p x) x := by
  by_cases h : p y < p x
  · have eq : add y (early p x) = early p x := by
      funext z; simp [add,early]; grind
    rw [eq]
  have sub : Sub (add x (early p x)) (early p y) := by
    intro z hz
    unfold add early at *
    grind
  have a := Rank.smaller sub (M := M) (x := y) win
  have b := M.step y (early p x)
  have comm : add y (add x (early p x)) = add x (add y (early p x)) := by
    funext z; simp [add,or_left_comm]
  rw [comm] at a
  unfold gain
  exact ⟨fun hx => Rank.smaller (fun _ h => Or.inr h) hx, fun _ => by omega⟩

/-- An interior anchor whose closed neighbourhood is certified
cannot still have an unknown changed neighbour. -/
theorem anchor (E : α → α → Prop) (K X : Mask α) (a b c z : α)
    (cert : Sub K X) (kb : K b) (kc : K c) (uz : ¬ K z)
    (ab : E a b) (ac : E a c) (az : E a z) (diff : b ≠ c)
    (cap : ∀ i j k, E a i → E a j → E a k → X i → X j → X k →
       i = j ∨ i = k ∨ j = k) : ¬ X z := by
  intro x
  have := cap b c z ab ac az (cert _ kb) (cert _ kc) x
  grind

/-- After two passes each shore has been updated. Charge a common
label to one missing certificate in its assigned neighbourhood. -/
theorem bill (m next live common load : Nat)
    (half : 2*next ≤ m) (visits : live ≤ 2*m + common)
    (assign : common ≤ load*(2*m)) :
    live + (4+4*load)*next ≤ (4+4*load)*m := by
  have := Nat.mul_le_mul_left load half
  simp only [Nat.add_mul,Nat.mul_left_comm load 2,Nat.mul_assoc] at *
  omega

end LinearMatroid.ProjectionCache
