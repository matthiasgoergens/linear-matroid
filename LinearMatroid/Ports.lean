import LinearMatroid.Cover

/-! Substitute one quotient pair into a class of interchangeable slots.
The parent rank takes a private set and a slot count, capped implicitly
by extending the function constantly past the available slots. -/
namespace LinearMatroid.Ports
variable {α β : Type}

structure Child (α : Type) where
  q : Rank α
  l : Rank α
  le : ∀ A, q.r A ≤ l.r A
  quot : ∀ A B, Sub A B → l.r A - q.r A ≤ l.r B - q.r B

structure Parent (β : Type) where
  r : Mask β → Nat → Nat
  zero : r (fun _ => False) 0 = 0
  privateRank : ∀ x A i, r A i ≤ r (add x A) i ∧ r (add x A) i ≤ r A i + 1
  slots : ∀ A i, r A i ≤ r A (i+1) ∧ r A (i+1) ≤ r A i + 1
  privDR : ∀ x A B i j, Sub A B → i ≤ j →
    r (add x B) j + r A i ≤ r (add x A) i + r B j
  slotDR : ∀ A B i j, Sub A B → i ≤ j →
    r B (j+1) + r A i ≤ r A (i+1) + r B j

variable (C : Child α) (P : Parent β)
abbrev left (X : Mask (α ⊕ β)) : Mask α := fun x => X (.inl x)
abbrev right (X : Mask (α ⊕ β)) : Mask β := fun x => X (.inr x)
def gap (A : Mask α) := C.l.r A - C.q.r A
def value (A : Mask α) (B : Mask β) := C.q.r A + P.r B (gap C A)

theorem greedy_step (x : α) (A : Mask α) (B : Mask β) :
    value C P (add x A) B = value C P A B +
      if C.q.r A < C.q.r (add x A) then 1
      else if C.l.r A < C.l.r (add x A) then
        P.r B (gap C A + 1) - P.r B (gap C A) else 0 := by
  have := C.q.step x A
  have := C.l.step x A
  have := C.le A
  have := C.quot A (add x A) (fun _ h => .inr h)
  have h : gap C (add x A) = gap C A ∨ gap C (add x A) = gap C A + 1 := by
    unfold gap; omega
  have := P.slots B (gap C A)
  unfold value
  rcases h with h|h <;> rw [h] <;> unfold gap at * <;> (repeat' split) <;> omega

private theorem dr (x : α) (A A' : Mask α) (B B' : Mask β)
    (ha : Sub A A') (hb : Sub B B') :
    value C P (add x A') B' + value C P A B ≤
      value C P (add x A) B + value C P A' B' := by
  rw [greedy_step,greedy_step]
  have := C.q.diminish x A A' ha
  have := C.l.diminish x A A' ha
  have := P.slots B' (gap C A')
  have := P.slotDR B B' (gap C A) (gap C A') hb (C.quot A A' ha)
  (repeat' split) <;> omega

def expand : Rank (α ⊕ β) where
  r X := value C P (left X) (right X)
  zero := by simp [value, gap, C.q.zero, C.l.zero, P.zero]
  step x X := by
    cases x with
    | inl a =>
      have e : left (add (.inl a) X) = add a (left X) := by funext z; simp [left,add]
      have f : right (add (.inl a) X) = right X := by funext z; simp [right,add]
      rw [e,f,greedy_step]
      have := P.slots (right X) (gap C (left X))
      (repeat' split) <;> omega
    | inr b =>
      have e : left (add (.inr b) X) = left X := by funext z; simp [left,add]
      have f : right (add (.inr b) X) = add b (right X) := by funext z; simp [right,add]
      rw [e,f]
      unfold value
      have := P.privateRank b (right X) (gap C (left X))
      omega
  diminish x X Y h := by
    have ha : Sub (left X) (left Y) := fun _ => h _
    have hb : Sub (right X) (right Y) := fun _ => h _
    cases x with
    | inl a =>
      have e (Z : Mask (α ⊕ β)) : left (add (.inl a) Z) = add a (left Z) := by
        funext z; simp [left,add]
      have f (Z : Mask (α ⊕ β)) : right (add (.inl a) Z) = right Z := by
        funext z; simp [right,add]
      rw [e,f,e,f]
      exact dr C P a _ _ _ _ ha hb
    | inr b =>
      have e (Z : Mask (α ⊕ β)) : left (add (.inr b) Z) = left Z := by
        funext z; simp [left,add]
      have f (Z : Mask (α ⊕ β)) : right (add (.inr b) Z) = add b (right Z) := by
        funext z; simp [right,add]
      rw [e,f,e,f]
      unfold value
      have := P.privDR b _ _ (gap C (left X)) (gap C (left Y)) hb (C.quot _ _ ha)
      omega

theorem preserve (T : Parent β)
    (h : ∀ A B i j, Sub A B → i ≤ j → T.r A i - P.r A i ≤ T.r B j - P.r B j)
    (X Y : Mask (α ⊕ β)) (s : Sub X Y) :
    (expand C T).r X - (expand C P).r X ≤ (expand C T).r Y - (expand C P).r Y := by
  simp only [expand, value, Nat.add_sub_add_left]
  exact h _ _ _ _ (fun _ => s _) (C.quot _ _ (fun _ => s _))

end LinearMatroid.Ports
