import LinearMatroid.ZeroFirst

/-! Rank and marginal accounting for independent mask tests on slices.
See SLICE_MASKS.md. -/
namespace LinearMatroid.SliceMasks
open Classical Freeze MaskLayers ZeroFirst
noncomputable section
variable {α : Type}

/-- Successive blocks contract all preceding blocks. -/
def sliced (M : Rank α) (A P : Mask α) : List (Mask α) → Nat
  | [] => 0
  | D :: ds => inc M P (meet D A) + sliced M A (join P D) ds

theorem telescope (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A : Mask α) (ds : List (Mask α)) (P : Mask α) :
    M.r (meet P A) + sliced M A P ds ≤ M.r A := by
  induction ds generalizing P with
  | nil =>
    have e := ZeroFirst.count M xs full (meet P A) A
    rw [show join (meet P A) A = A by funext x; simp [join,meet]] at e
    simp only [sliced]; omega
  | cons D ds ih =>
    have e := dr M xs full (A := meet P A) (B := P) (fun _ a => a.1) (meet D A)
    rw [show join (meet P A) (meet D A) = meet (join P D) A by
      funext x; simp only [join,meet]; grind] at e
    have := ih (join P D)
    have := ZeroFirst.count M xs full P (meet D A)
    simp only [sliced,inc]; omega

/-- Subtracting winner counts charges a changed membership only once,
even if there are many slices. -/
theorem transfer (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A : Mask α) (ds : List (Mask α)) (old new k : Nat)
    (changed : old ≤ new + k) :
    sliced M A (fun _ => False) ds + old ≤ M.r A + new + k := by
  have := telescope M xs full A ds (fun _ => False)
  omega

/-- Average the next independent draw for one block. The two lists
index the same marginal law, even if the original draws were coupled. -/
theorem resample {β : Type} (f g : β → Rat) (ys : List β) :
    (ys.map (fun y => (ys.map (fun z => f y + g z)).sum)).sum =
      ys.length * (ys.map (fun y => f y + g y)).sum := by
  have aux (a : Rat) (xs : List β) :
      (xs.map (fun z => a + g z)).sum = xs.length * a + (xs.map g).sum := by
    induction xs <;> simp only [List.map_nil,List.sum_nil,List.length_nil,
      List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add] at * <;> grind
  simp only [aux]
  have lin (a b : Rat) (xs : List β) :
      (xs.map (fun y => a * f y + b)).sum =
        a * (xs.map f).sum + xs.length * b := by
    induction xs <;> simp only [List.map_nil,List.sum_nil,List.length_nil,
      List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add] at * <;> grind
  have plus (xs : List β) :
      (xs.map (fun y => f y + g y)).sum = (xs.map f).sum + (xs.map g).sum := by
    induction xs <;> simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at * <;> grind
  rw [lin,plus]
  grind

/-- For binary indicators, replacing conditional winner probabilities
by their prior values costs at most the absolute movement. -/
theorem decouple (a p q : Rat) (lo : 0 ≤ a) (hi : a ≤ 1) :
    a*q - a*p ≤ if p ≤ q then q-p else p-q := by
  split
  · have := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (show 0 ≤ q-p by grind)
    grind
  · have := Rat.mul_nonneg lo (show 0 ≤ p-q by grind)
    grind

/-- Switching from X to a larger mask Y at a slice boundary P
costs only the slack of X. -/
theorem switch (f : Mask α → Nat) (sm : Submod f)
    (P X Y : Mask α) (h : Sub X Y) :
    f (meet P X) ≤ f (meet P Y) + f X := by
  have u := sm (meet P Y) X
  rw [show meet (meet P Y) X = meet P X by
    funext x; have := h x; simp only [meet]; grind] at u
  omega

/-- A trace increment is bounded by the corresponding change in
slack on intersected prefixes. This relation is the hypothesis 'step'
after moving negative terms to the other side. -/
inductive Diagonal (f : Mask α → Nat) :
    Mask α → Mask α → Nat → Nat → Nat → Prop where
  | start (X : Mask α) : Diagonal f (fun _ => False) X 0 0 0
  | advance {P X r c b} (D : Mask α) (gain count : Nat)
      (prev : Diagonal f P X r c b)
      (step : gain + f (meet P X) ≤ count + f (meet (join P D) X)) :
      Diagonal f (join P D) X (r + gain) (c + count) b
  | change {P X r c b} (Y : Mask α) (h : Sub X Y)
      (prev : Diagonal f P X r c b) : Diagonal f P Y r c (b + f X)

theorem chain (f : Mask α → Nat) (sm : Submod f)
    {P X : Mask α} {r c b : Nat} (run : Diagonal f P X r c b) :
    r ≤ c + b + f (meet P X) := by
  induction run with
  | start => omega
  | advance => omega
  | @change P X r c b Y h _ ih =>
    have := switch f sm P X Y h
    omega

end
end LinearMatroid.SliceMasks
