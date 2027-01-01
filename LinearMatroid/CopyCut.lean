import Std

/-! Copying hidden membership along a sampled comparison graph. -/
namespace LinearMatroid.CopyCut
variable {α : Type}

/-- A vertex that already chose a parent before being used as a source
can transmit its bit from that parent, corrected by a flag. -/
def decode (parent : α → α) (linked flag root : α → Bool) : Nat → α → Bool
  | 0, x => root x
  | t+1, x => if linked x then xor (flag x) (decode parent linked flag root t (parent x))
              else root x

structure Record (α : Type) where
  parent : α → α
  time : α → Nat
  linked : α → Bool
  used : α → Prop
  earlier : ∀ x, used x → linked x = true → time (parent x) < time x
  source : ∀ x, linked x = true → used (parent x)

variable (R : Record α) (truth flag root : α → Bool)

def answer (t : Nat) (x : α) :=
  decode R.parent R.linked flag root t (R.parent x)

theorem exactSource
    (bit : ∀ x, R.used x → R.linked x = false → root x = truth x)
    (flip : ∀ x, R.used x → R.linked x = true →
      flag x = xor (truth x) (truth (R.parent x)))
    (t : Nat) (x : α) (hx : R.used x) (h : R.time x ≤ t) :
    decode R.parent R.linked flag root t x = truth x := by
  induction t generalizing x with
  | zero =>
    have l : R.linked x = false := by
      cases e : R.linked x with
      | false => rfl
      | true => have := R.earlier x hx e; omega
    exact bit x hx l
  | succ t ih =>
    cases e : R.linked x with
    | false => simp [decode,e,bit x hx e]
    | true =>
      have lt := R.earlier x hx e
      have a := ih (R.parent x) (R.source x e) (by omega)
      simp only [decode,e,ite_true,flip x hx e,a]
      cases truth x <;> cases truth (R.parent x) <;> rfl

/-- Prediction uses the first chosen neighbour even when the vertex
itself later supplies a root bit. There is no propagation of errors. -/
theorem mistake
    (bit : ∀ x, R.used x → R.linked x = false → root x = truth x)
    (flip : ∀ x, R.used x → R.linked x = true →
      flag x = xor (truth x) (truth (R.parent x)))
    (t : Nat) (x : α) (hx : R.used (R.parent x)) (h : R.time (R.parent x) ≤ t) :
    answer R flag root t x ≠ truth x ↔ truth (R.parent x) ≠ truth x := by
  unfold answer
  rw [exactSource R truth flag root bit flip t _ hx h]

/-- First-hit sampling with inclusion probability 1/D. The bad-event
mass per round is at most b/D times the probability of still waiting. -/
theorem firstHit (D b : Rat) (a : List (Rat × Rat))
    (bound : ∀ p ∈ a, D * p.2 ≤ b * p.1) :
    D * (a.map Prod.snd).sum ≤ b * (a.map Prod.fst).sum := by
  induction a with
  | nil => simp
  | cons p a ih =>
    specialize ih (fun q h => bound q (List.mem_cons_of_mem _ h))
    have h := bound p (by simp)
    simp only [List.map,List.sum_cons,Rat.mul_add]
    grind

/-- A square array of D = s² possible flags per block. Within an occupied
block each flag index fits in 2s bits including a continuation bit. -/
theorem flags (s labels hits blocks : Nat)
    (cap : blocks * (s*s) ≤ labels + s*s)
    (few : s*s*s*hits ≤ labels) :
    (blocks + 2*s*hits)*(s*s) ≤ 3*labels + s*s := by
  grind

end LinearMatroid.CopyCut
