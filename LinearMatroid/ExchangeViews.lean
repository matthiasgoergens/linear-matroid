import LinearMatroid.GroupReplay

/-! Counting rare common transcripts with arbitrary integer masses.
The list of candidate reports may differ for every view. -/
namespace LinearMatroid.ExchangeViews
variable {α β γ : Type}

def total (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem mono (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem scale (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x * k + total xs _ = (f x + total xs f) * k
    rw [ih, Nat.add_mul]

theorem add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change f x + g x + total xs _ = f x + total xs f + (g x + total xs g)
    rw [ih]
    omega

/-- Double count list entries, weighted by the view masses. -/
theorem incidence (ts : List α) (us : List β) (w : β → Nat) (a : α → β → Nat)
    (K : Nat) (cap : ∀ u ∈ us, total ts (fun t => a t u) ≤ K) :
    total ts (fun t => total us (fun u => a t u * w u)) ≤ total us w * K := by
  induction us with
  | nil => induction ts <;> simp_all [total]
  | cons u us ih =>
    change total ts (fun t => a t u * w u + total us (fun v => a t v * w v)) ≤
      (w u + total us w) * K
    rw [add, scale, Nat.add_mul, Nat.mul_comm (w u)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (cap u (by simp)))
      (ih fun v h => cap v (by simp [h]))

/-- The omitted popular transcripts have small true mass. -/
theorem popular (ts : List α) (law pop : α → Nat) (cut atom budget : Nat)
    (small : ∀ t ∈ ts, law t ≤ atom) (large : ∀ t ∈ ts, cut ≤ pop t)
    (cap : total ts pop ≤ budget) :
    total ts law * cut ≤ budget * atom := by
  rw [← scale]
  refine Nat.le_trans (mono ts _ (fun t => pop t * atom) ?_) ?_
  · intro t ht
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (large t ht) (small t ht)
  · rw [scale]
    exact Nat.mul_le_mul_right _ cap

/-- Under independent views the sum of the masses of the rectangles
for the remaining transcripts is small, even when they overlap. -/
theorem rare (ts : List α) (pop other : α → Nat) (cut budget : Nat)
    (cold : ∀ t ∈ ts, pop t ≤ cut) (cap : total ts other ≤ budget) :
    total ts (fun t => pop t * other t) ≤ budget * cut := by
  refine Nat.le_trans (mono ts _ (fun t => other t * cut) ?_) ?_
  · intro t ht
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cold t ht)
  · rw [scale]
    exact Nat.mul_le_mul_right _ cap

/-- Index the rows and columns by their common slice order.
Every perfect matching of an upper triangular graph is diagonal. -/
theorem diagonal (rows : List Nat) (edges : List (Nat × Nat))
    (left : (edges.map Prod.fst).Perm rows)
    (right : (edges.map Prod.snd).Perm rows)
    (upper : ∀ e ∈ edges, e.1 ≤ e.2) : ∀ e ∈ edges, e.1 = e.2 := by
  apply Seal.noCross id (rows.map fun x => (x,x)) edges _ upper
  · simpa [List.map_map, Function.comp_def] using left
  · simpa [List.map_map, Function.comp_def] using right
  · simp

end LinearMatroid.ExchangeViews
