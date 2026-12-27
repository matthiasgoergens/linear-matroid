import LinearMatroid.PriceRegions

/-! Hidden minimum prices. A histogram of the sources of minima
determines the entire table, even on overlapping sets. -/
namespace LinearMatroid.UnorderedPrices
open Classical PriceRegions InversionMatch
noncomputable section
variable {α ι : Type}

private theorem permSum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons | swap | trans => (try simp only [List.sum_cons] at *) <;> omega

theorem decode (xs : List α) (cost : ι → Nat) (f g : α → ι)
    (cheap : ∀ x ∈ xs, f x ≠ g x → cost (f x) < cost (g x))
    (hist : (xs.map f).Perm (xs.map g)) : xs.map f = xs.map g := by
  have help (ys : List α) (sub : ∀ x ∈ ys, x ∈ xs) :
      ((ys.map f).map cost).sum ≤ ((ys.map g).map cost).sum ∧
      (((ys.map f).map cost).sum = ((ys.map g).map cost).sum → ys.map f = ys.map g) := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨le,eq⟩ := ih (fun y h => sub y (by simp [h]))
      simp only [List.map_cons,List.sum_cons]
      by_cases e : f x = g x
      · rw [e]
        exact ⟨by omega, fun h => by rw [eq (by omega)]⟩
      have := cheap x (sub _ (by simp)) e
      exact ⟨by omega, fun _ => by omega⟩
  exact (help xs (fun _ h => h)).2 (permSum (hist.map cost))

/-- With known owners, all labels in one fibre are classified by
one cutoff. Nested initial segments of equal size agree. -/
theorem fibre (xs : List α) (w : α → Nat) (s t : Nat)
    (same : (xs.filter (fun x => decide (w x ≤ s))).length =
      (xs.filter (fun x => decide (w x ≤ t))).length) :
    ∀ x ∈ xs, w x ≤ s ↔ w x ≤ t := by
  have aux (a b : Nat) (ab : a ≤ b) (ys : List α) :
      let l := ys.filter (fun x => decide (w x ≤ a))
      let r := ys.filter (fun x => decide (w x ≤ b))
      l.length ≤ r.length ∧ (l.length = r.length → ∀ x ∈ ys, w x ≤ a ↔ w x ≤ b) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      dsimp only at ih ⊢
      by_cases h : w y ≤ a
      · simp [h,Nat.le_trans h ab]
        grind
      by_cases j : w y ≤ b
      · simp [h,j]
        omega
      simp [h,j]
      grind
  rcases Nat.le_total s t with h | h
  · exact (aux s t h xs).2 same
  · exact fun x hx => ((aux t s h xs).2 same.symm x hx).symm

/-- For every row containing an outsider, tightness forces in its
exchange partners. Minima of row cutoffs then respect exchanges. -/
theorem rowPrices (G : Mask α) (arc : α → α → Prop) (S : ι → Mask α)
    (w price : α → Nat) (cut : ι → Nat) (owner : α → ι)
    (mem : ∀ x, S (owner x) x)
    (attain : ∀ x, price x = cut (owner x))
    (least : ∀ x i, S i x → price x ≤ cut i)
    (closed : ∀ b y, arc b y → ∀ i, S i y → S i b)
    (early : ∀ x, G x → ∀ i, S i x → w x ≤ cut i) :
    (∀ b y, arc b y → price b ≤ price y) ∧
    (∀ x, G x → classify w price x) ∧
    (∀ x, (∃ i, S i x ∧ cut i < w x) → ¬ classify w price x) := by
  refine ⟨fun b y h => ?_,fun x g => ?_,fun x h => ?_⟩
  · rw [attain y]
    exact least b _ (closed b y h _ (mem y))
  · unfold classify
    rw [attain x]
    exact early x g _ (mem x)
  · obtain ⟨i,h,u⟩ := h
    exact fun e => Nat.not_lt_of_ge (Nat.le_trans e (least x i h)) u

end
end LinearMatroid.UnorderedPrices
