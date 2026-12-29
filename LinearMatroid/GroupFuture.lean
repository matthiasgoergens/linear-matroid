import LinearMatroid.FutureTrees

/-! Aggregate advice for a fixed proposed public traversal. Each local
choice carries its counts by key and the sum of its public tie costs.
The rows may belong to different matroids. -/
namespace LinearMatroid.GroupFuture

variable {K B : Type}

structure Choice (K B : Type) where
  basis : B
  wins : K → Nat
  tie : Nat

def bill (keys : List K) (price count : K → Nat) : Nat :=
  (keys.map fun k => price k * count k).sum

def total (xs : List (Choice K B)) (k : K) : Nat :=
  (xs.map fun x => x.wins k).sum

def ties (xs : List (Choice K B)) := (xs.map Choice.tie).sum

def cost (keys : List K) (price : K → Nat) (x : Choice K B) :=
  bill keys price x.wins + x.tie

theorem factor (keys : List K) (price : K → Nat) (xs : List (Choice K B)) :
    (xs.map (cost keys price)).sum = bill keys price (total xs) + ties xs := by
  have add (x : Choice K B) (ys : List (Choice K B)) :
      bill keys price (total (x :: ys)) = bill keys price x.wins + bill keys price (total ys) := by
    induction keys with
    | nil => rfl
    | cons k ks ih =>
      simp only [bill, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, show total (x :: ys) k = x.wins k + total ys k by simp [total], Nat.mul_add]
      omega
  induction xs with
  | nil =>
    simp [bill, total, ties]
    clear add
    induction keys with
    | nil => rfl
    | cons k ks ih => simp [← ih]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, add]
    simp only [cost, ties, List.map_cons, List.sum_cons]
    omega

/-- Local optimality against each proposed alternative, with strict
inequality whenever it changes the local basis. -/
def beats (f : Choice K B → Nat) (x y : Choice K B) : Prop :=
  f x ≤ f y ∧ (f x = f y → x.basis = y.basis)

inductive Rows {α : Type} (rel : α → α → Prop) : List α → List α → Prop
  | nil : Rows rel [] []
  | cons {x y xs ys} : rel x y → Rows rel xs ys → Rows rel (x :: xs) (y :: ys)

theorem combine {f : Choice K B → Nat} {xs ys : List (Choice K B)}
    (h : Rows (beats f) xs ys) :
    (xs.map f).sum ≤ (ys.map f).sum ∧
    ((xs.map f).sum = (ys.map f).sum → xs.map Choice.basis = ys.map Choice.basis) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.map_cons, List.sum_cons, List.cons.injEq]
    unfold beats at h
    exact ⟨by omega, fun he => ⟨h.2 (by omega), ih.2 (by omega)⟩⟩

/-- One total per key recovers every local answer by minimising public
tie cost among tuples with those totals. -/
theorem recover {keys : List K} {price : K → Nat} {xs ys : List (Choice K B)}
    (opt : Rows (beats (cost keys price)) xs ys)
    (same : total xs = total ys) (cheap : ties ys ≤ ties xs) :
    xs.map Choice.basis = ys.map Choice.basis := by
  obtain ⟨le, eq⟩ := combine opt
  apply eq
  rw [factor, factor, same] at le ⊢
  omega

/-- X pays for the hidden choices. The extra term includes the
up-front aggregate code, headers, cut positions and mass growth. -/
theorem accuracy {a p x f r t extra q m : Nat} (ha : 0 < a)
    (run : FutureTrees.Run a p x f r (2*t))
    (reward : 2*a*r ≤ p + extra + x)
    (budget : 4*q*(2*p+extra) ≤ a*m) (small : 8*q*t ≤ m) :
    2*q*f ≤ m := by
  have step := FutureTrees.telescope run
  have bound : a*f ≤ 2*p + extra + 2*a*t := by
    rw [Nat.mul_add] at step
    rw [Nat.mul_assoc 2] at reward ⊢
    rw [Nat.mul_left_comm a 2] at step
    omega
  have h := Nat.mul_le_mul_left (4*q) bound
  have s := Nat.mul_le_mul_left a small
  apply Nat.le_of_mul_le_mul_left _ ha
  grind

end LinearMatroid.GroupFuture
