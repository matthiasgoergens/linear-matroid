import Std

/-! Aggregate local errors of a noisy integer layering. Incoming labels
are left free on expansion, outgoing prescriptions and strict crossings
are charged individually. -/
namespace LinearMatroid.ScoreLayers
open Classical
noncomputable section

def gap (f g : Nat) := (f-g) + (g-f)
def between (f g i : Nat) := f < i ∧ i < g ∨ g < i ∧ i < f
def fee (f g i : Nat) (bad : Prop) :=
  (if between f g i then 1 else 0) + (if i = f ∧ f ≠ g ∧ bad then 1 else 0)

theorem cross (f g m : Nat) :
    ((List.range m).map (fun i => if between f g i then 1 else 0)).sum =
      (min m g - (f+1)) + (min m f - (g+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    unfold between
    split <;> omega

theorem charge (f g m : Nat) (bad : Prop) :
    ((List.range m).map (fun i => fee f g i bad)).sum + (if f ≠ g then 1 else 0)
      ≤ gap f g + (if f ≠ g ∧ bad then 1 else 0) := by
  have aux (k : Nat) :
      ((List.range k).map (fun i => fee f g i bad)).sum =
      ((List.range k).map (fun i => if between f g i then 1 else 0)).sum +
      (if f < k ∧ f ≠ g ∧ bad then 1 else 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, ih,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      unfold fee
      grind
  rw [aux, cross]
  unfold gap
  grind

variable {α : Type}

theorem transpose (xs : List α) (ys : List Nat) (u : α → Nat → Nat) :
    (ys.map (fun i => (xs.map (fun x => u x i)).sum)).sum =
    (xs.map (fun x => (ys.map (u x)).sum)).sum := by
  induction xs with
  | nil => induction ys <;> simp_all
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction ys with
    | nil => simp
    | cons i ys ih =>
      simp only [List.map_cons, List.sum_cons] at *
      omega

private theorem sumLe (xs : List α) (p q : α → Nat) (h : ∀ x, p x ≤ q x) :
    (xs.map p).sum ≤ (xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa using Nat.add_le_add (h x) ih

theorem total (xs : List α) (m : Nat) (f g : α → Nat) (bad : α → Prop)
    (stationary : Nat → Nat) (h : ∀ i, stationary i ≤
      (xs.map (fun x => fee (f x) (g x) i (bad x))).sum) :
    ((List.range m).map stationary).sum +
      (xs.map (fun x => if f x ≠ g x then 1 else 0)).sum ≤
      (xs.map (fun x => gap (f x) (g x) +
        (if f x ≠ g x ∧ bad x then 1 else 0))).sum := by
  refine Nat.le_trans (Nat.add_le_add (sumLe (List.range m) _ _ h) (Nat.le_refl _)) ?_
  rw [transpose xs _ (fun x i => fee (f x) (g x) i (bad x))]
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := charge (f x) (g x) m (bad x)
    omega

end
end LinearMatroid.ScoreLayers
