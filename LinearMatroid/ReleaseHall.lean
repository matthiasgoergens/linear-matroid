import LinearMatroid.ReleaseRange

namespace LinearMatroid.ReleaseHall
open Classical LocalOrder LayoutSlack ReleaseRange
variable {α : Type}

/-- Apply to the cut consisting of outsider vertices and all their allowed
row neighbours. The lifted excess bounds their Hall deficiency. -/
theorem excess (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    {A B D : Mask α} (ab : Sub A B) (bd : Sub B D) (X : Mask α)
    (ind : ∀ C, Sub C B → M.r C = M.r (fun y => C y ∧ X y) +
        M.r (fun y => C y ∧ ¬ X y))
    (span : ∀ E, Sub B E → M.r E = M.r B) :
    count M xs A X D - M.r (fun y => B y ∧ X y) ≤
      inside M xs (fun y => B y ∧ X y) X (fun y => B y ∨ X y) := by
  have h := ReleaseRange.maximum M xs full ab bd X ind span
  have eq : (fun y => (B y ∧ X y) ∧ X y) = (fun y => B y ∧ X y) := by
    funext y
    simp
  unfold count at *
  rw [eq] at h
  omega

def cross (k : Mask α → Mask α → Nat) (U : Mask α) :=
  k U (fun x => ¬ U x)

/-- Each of the four right-hand cuts is fair if T is a fair block
colouring and U is a fixed union of blocks. -/
theorem four (k : Mask α → Mask α → Nat)
    (mono : ∀ a b c d, Sub a c → Sub b d → k a b ≤ k c d)
    (rows : ∀ a b t : Mask α, k a b ≤
      k (fun x => a x ∧ t x) b + k (fun x => a x ∧ ¬ t x) b)
    (cols : ∀ a b t : Mask α, k a b ≤
      k a (fun x => b x ∧ t x) + k a (fun x => b x ∧ ¬ t x))
    (U T : Mask α) :
    cross k U ≤ cross k T + cross k (fun x => ¬ T x) +
      cross k (fun x => U x ↔ T x) + cross k (fun x => ¬ (U x ↔ T x)) := by
  let V : Mask α := fun x => ¬ U x
  let P : Mask α := fun x => U x ∧ T x
  let N : Mask α := fun x => U x ∧ ¬ T x
  have h (a b c : Mask α) (l : ∀ x, a x → c x) (r : ∀ x, b x → ¬ c x) :
      k a b ≤ cross k c := mono _ _ _ _ l r
  have a := h P (fun x => V x ∧ ¬ T x) T (fun _ z => z.2) (by unfold V; grind)
  have b := h P (fun x => V x ∧ T x) (fun x => U x ↔ T x)
    (by unfold P; grind) (by unfold V; grind)
  have c := h N (fun x => V x ∧ ¬ T x) (fun x => ¬ (U x ↔ T x))
    (by unfold N; grind) (by unfold V; grind)
  have d := h N (fun x => V x ∧ T x) (fun x => ¬ T x)
    (fun _ z => z.2) (by unfold V; grind)
  have e : cross k U ≤ k P V + k N V := rows U V T
  have f := cols P V T
  have g := cols N V T
  omega

end LinearMatroid.ReleaseHall
