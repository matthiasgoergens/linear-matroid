import LinearMatroid.CountCover

/-! Packet drops and the sparse-jump filter for exact merging. -/
namespace LinearMatroid.DropMerge
open CountCover CountRepair SwapComponents Classical
noncomputable section
variable {α : Type} (f : Poly α)

def gain (T A : Mask α) := f.f (cup T A) - f.f A

theorem antitone (T : Mask α) {A B : Mask α} (ab : Sub A B) :
    gain f T B ≤ gain f T A := by
  have h := f.sub (cup T A) B
  have l := f.mono A (cap (cup T A) B) (fun x hx => ⟨Or.inr hx, ab x hx⟩)
  change f.f (cap (cup T A) B) + f.f (cup (cup T A) B) ≤ _ at h
  rw [show cup (cup T A) B = cup T B by funext x; unfold cup; specialize ab x; grind] at h
  unfold gain
  omega

/-- The gap between deletion and contraction at the next key
is exactly a loss of the packet's marginal. -/
theorem boundary (T A : Mask α) (x : α) :
    inc f x (cup T A) < inc f x A ↔ gain f T (add x A) < gain f T A := by
  have m (S : Mask α) := f.mono S (add x S) (fun _ h => Or.inr h)
  have t (S : Mask α) := f.mono S (cup T S) (fun _ h => Or.inr h)
  have := m A
  have := m (cup T A)
  have := t A
  have q := t (add x A)
  unfold inc gain
  rw [show cup T (add x A) = add x (cup T A) by funext y; unfold cup add; grind] at q ⊢
  omega

def drops (T : Mask α) (chain : List (Mask α × Mask α)) :=
  (chain.map fun e => if gain f T e.2 < gain f T e.1 then 1 else 0).sum

def shift (T : Mask α) (chain : List (Mask α × Mask α)) :=
  chain.map fun e => (cup T e.1, cup T e.2)

/-- Each drop of a merged key charges one constituent. -/
theorem packet (T U : Mask α) (chain : List (Mask α × Mask α)) :
    drops f (cup T U) chain ≤ drops f T chain + drops f U (shift T chain) := by
  have split (S : Mask α) : gain f (cup T U) S = gain f T S + gain f U (cup T S) := by
    have := f.mono S (cup T S) (fun _ h => Or.inr h)
    have := f.mono (cup T S) (cup U (cup T S)) (fun _ h => Or.inr h)
    unfold gain
    rw [show cup (cup T U) S = cup U (cup T S) by funext y; unfold cup; grind]
    omega
  induction chain with
  | nil => simp [drops, shift]
  | cons e es ih =>
    simp only [drops, shift, List.map_cons, List.sum_cons] at ih ⊢
    rw [split, split]
    split <;> split <;> split <;> omega

/-- Tight zero witnesses are closed under intersection. -/
theorem zeroMeet (v : Base f) (x : α) {A B : Mask α}
    (a : tight v A) (b : tight v B) (za : f.f (add x A) = f.f A)
    (zb : f.f (add x B) = f.f B) :
    tight v (cap A B) ∧ f.f (add x (cap A B)) = f.f (cap A B) := by
  have m := meet v a b
  refine ⟨m, ?_⟩
  have h := f.sub (add x A) (add x B)
  change f.f (cap (add x A) (add x B)) + f.f (cup (add x A) (add x B)) ≤ _ at h
  rw [show cap (add x A) (add x B) = add x (cap A B) by funext y; unfold cap add; grind] at h
  have := f.mono (cup A B) (cup (add x A) (add x B)) (by unfold Sub cup add; grind)
  have := f.mono (cap A B) (add x (cap A B)) (fun _ z => Or.inr z)
  have := v.modular A B
  have := v.bounded (cup A B)
  unfold tight at *
  omega

/-- One subset test against the least witness suffices. -/
theorem filter (v : Base f) (x : α) (S T P : Mask α)
    (w : f.f (add x T) = f.f T)
    (least : ∀ A, Sub A S → tight v A → f.f (add x A) = f.f A → Sub T A)
    (sub : Sub P S) (sat : tight v P) :
    f.f (add x P) = f.f P ↔ Sub T P := by
  refine ⟨least P sub sat, fun h => ?_⟩
  have := antitone f (fun z => z = x) h
  change f.f (add x P) - f.f P ≤ f.f (add x T) - f.f T at this
  have := f.mono P (add x P) (fun _ z => Or.inr z)
  omega

/-- A key fixed at both endpoints keeps the same marginal throughout
the interval. Swapping it past another available key is harmless. -/
theorem frozen (x y : α) {A S B : Mask α} (lo : Sub A S)
    (hi : Sub (add y S) B) (off : ¬ B x) (fixed : inc f x A = inc f x B) :
    inc f y (add x S) = inc f y S := slide f x y lo hi off fixed

/-- Four helper calls, each with a pilot and survivors, and a final
merge. p = 1/b, at most r jumps per helper, gap plus cover ≤ r. -/
theorem size (n b r aux : Nat) (small : b*b*r ≤ n)
    (bound : b*aux ≤ 4*(3*n+b*b*r) + n+b*r) (pos : 1 ≤ b) :
    b*aux ≤ 18*n := by
  have := Nat.mul_le_mul_right (b*r) pos
  rw [Nat.one_mul, ← Nat.mul_assoc] at this
  omega

end
end LinearMatroid.DropMerge
