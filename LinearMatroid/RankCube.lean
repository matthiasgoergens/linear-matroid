import Std

/-! Staggered cube coordinates, and the private/shared slot wiring
used to make the rank of every quota independent of the hidden scales. -/
namespace LinearMatroid.RankCube

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem constant {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (eq : ∀ a ∈ xs, f a = c) : total xs f = xs.length * c := by
  unfold total
  rw [List.map_congr_left (g := fun _ => c) eq,List.map_const',List.sum_replicate_nat]

theorem transpose (xs ys : List Nat) (f : Nat → Nat → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  have add (l : List Nat) (u v : Nat → Nat) :
      total l (fun i => u i + v i) = total l u + total l v := by
    induction l <;> simp_all [total]; omega
  induction xs with
  | nil => simp [total,List.map_const',List.sum_replicate_nat]
  | cons x t ih =>
    rw [show total (x::t) (fun i => total ys (f i)) =
         total ys (f x) + total t (fun i => total ys (f i)) by simp [total],ih,← add]
    simp [total]

theorem rectangle (h t : Nat) (f : Nat → Nat) :
    total (List.range h) (fun k => total (List.range t) (fun r => f (k*t+r))) =
      total (List.range (h*t)) f := by
  induction h with
  | zero => simp [total]
  | succ h ih =>
    rw [List.range_succ,Nat.succ_mul,List.range_add]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]

/-- The layer at a+ht+l*t+r uses split a+k*t+r for each k. -/
def fixed (h t u : Nat) :=
  total (List.range h) fun l => total (List.range t) fun r =>
    total (List.range h) fun k =>
      if k*t+r < u ∧ u ≤ h*t+l*t+r then 1 else 0

theorem rise (h t u : Nat) (small : u ≤ h*t) : fixed h t u = h*u := by
  unfold fixed
  rw [constant _ _ u, List.length_range]
  intro l _
  have e : total (List.range (h*t)) (fun i => if i < u then 1 else 0) = u := by
    let f := fun i : Nat => if i < u then 1 else 0
    have a := constant (List.range u) f 1 (by intro i m; simp [f,List.mem_range.mp m])
    have b := constant (List.range (h*t-u)) (fun i => f (u+i)) 0 (by simp [f])
    have z := @List.range_add u (h*t-u)
    rw [Nat.add_sub_of_le small] at z
    change total _ f = _
    rw [z]
    simp only [total,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.length_range] at a b ⊢
    rw [a,b]; simp
  refine Eq.trans ?_ e
  rw [← rectangle, transpose]
  apply congrArg (total (List.range h))
  funext k
  apply congrArg (total (List.range t))
  funext r
  simp [show u ≤ h*t+l*t+r by omega]

theorem fall (h t u : Nat) (big : h*t ≤ u) (endpt : u ≤ h*t+h*t) :
    fixed h t u = h*(h*t+h*t-u) := by
  let f := fun i => if u ≤ h*t+i then h else 0
  have a : fixed h t u = total (List.range (h*t)) f := by
    rw [← rectangle]
    unfold fixed total
    apply congrArg List.sum
    apply List.map_congr_left
    intro l _
    apply congrArg List.sum
    apply List.map_congr_left
    intro r m
    have rm := List.mem_range.mp m
    have p := constant (List.range h)
      (fun k => if k*t+r < u ∧ u ≤ h*t+l*t+r then 1 else 0)
      (if u ≤ h*t+l*t+r then 1 else 0) (by
        intro k b
        have := Nat.mul_le_mul_right t (List.mem_range.mp b)
        rw [Nat.succ_mul] at this
        simp [show k*t+r < u by omega])
    rw [List.length_range] at p
    unfold total at p
    rw [p]
    simp [f,← Nat.add_assoc]; split <;> simp
  have z := @List.range_add (u-h*t) (h*t+h*t-u)
  rw [show u-h*t+(h*t+h*t-u) = h*t by omega] at z
  have b := constant (List.range (u-h*t)) f 0 (by
    intro i m; have := List.mem_range.mp m; simp [f,show ¬u ≤ h*t+i by omega])
  have c := constant (List.range (h*t+h*t-u)) (fun i => f (u-h*t+i)) h
    (by intro i _; simp [f,show u ≤ h*t+(u-h*t+i) by omega])
  rw [a,z]
  simp only [total,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    List.length_range] at b c ⊢
  rw [b,c]; simp [Nat.mul_comm]

/-- At a decreasing step the last q slots of a leaf are identified
with the first q on the corresponding leaf of the other child. -/
def place (n : Nat) (side : Bool) (i : Nat) : Bool × Nat :=
  if i < n then (side,i) else (!side,i-n)

theorem inject (n : Nat) (s : Bool) (i j : Nat)
    (eq : place n s i = place n s j) : i = j := by
  unfold place at eq
  split at eq <;> split at eq <;> cases s <;> simp at eq <;> omega

theorem range (n q : Nat) (enough : q ≤ n) (s : Bool) (i : Nat)
    (old : i < n+q) : (place n s i).2 < n := by
  unfold place; split <;> simp only <;> omega

theorem survives (n : Nat) (s : Bool) (i : Nat) (hi : i < n) :
    place n s i = (s,i) := by simp [place,hi]

/-- j and i use the same offset. A fixed i, k and offset give one
window start. The h choices of l put j after the next split. -/
theorem stagger (a h t l r k : Nat) (hl : l < h) (hr : r < t) (hk : k < h) :
    let i := a+k*t+r
    let j := a+h*t+l*t+r
    i+t ≤ j ∧ j < a+2*h*t ∧ j ≤ i+2*h*t := by
  have u := Nat.mul_le_mul_right t hl
  have v := Nat.mul_le_mul_right t hk
  rw [Nat.succ_mul] at u v
  rw [show 2*h*t = h*t + h*t by rw [Nat.two_mul,Nat.add_mul]]
  dsimp; omega

/-- Counts in units of q times the number of descendant leaves.
The rank excess of the active layers is f. Private leaf slots
contribute K and the remaining shared slots contribute K-f. -/
theorem balance (H K f : Nat) (cap : f ≤ K) :
    H + f + K + (K-f) = H + 2*K := by omega

end LinearMatroid.RankCube
