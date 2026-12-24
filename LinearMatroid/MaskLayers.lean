import LinearMatroid.Posterior

/-! Submodular savings when replacing a family by its level sets
pay for the connectivity of any one input mask within those levels. -/
namespace LinearMatroid.MaskLayers
open Classical Freeze
noncomputable section
variable {α : Type}

def hits : List (Mask α) → α → Nat
  | [], _ => 0
  | A::xs, x => hits xs x + if A x then 1 else 0

def level (xs : List (Mask α)) (j : Nat) : Mask α := fun x => j ≤ hits xs x

def meet (A B : Mask α) : Mask α := fun x => A x ∧ B x

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f (n+1)

def cost (h : Mask α → Nat) (xs : List (Mask α)) :=
  total (fun j => h (level xs j)) xs.length

def load (h : Mask α → Nat) (xs : List (Mask α)) := (xs.map h).sum

def Submod (h : Mask α → Nat) :=
  ∀ A B, h (join A B) + h (meet A B) ≤ h A + h B

/-- Connectivity of the A-cut in the jth layer, after contracting
the higher levels. With rank minus a modular term the term cancels. -/
def cut (h : Mask α → Nat) (xs : List (Mask α)) (A : Mask α) (j : Nat) :=
  let T := level xs (j+1)
  let D := level xs j
  h (join T (meet D A)) + h (join T (fun x => D x ∧ ¬ A x)) - (h T + h D)

theorem step (h : Mask α → Nat) (sub : Submod h) (xs : List (Mask α))
    (A : Mask α) (i : Nat) :
    cut h (A::xs) A (i+1) + h (level (A::xs) (i+1)) + h (meet A (level xs (i+1))) ≤
      h (level xs (i+1)) + h (meet A (level xs i)) := by
  let T := level (A::xs) (i+2)
  let D := level (A::xs) (i+1)
  let R := level xs (i+1)
  let B := meet A (level xs i)
  have left : join T (meet D A) = join T B := by
    funext x
    simp only [T,D,B,join,meet,level,hits]
    split <;> grind
  have right : join T (fun x => D x ∧ ¬ A x) = R := by
    funext x
    simp only [T,D,R,join,level,hits]
    split <;> grind
  have e : meet T B = meet A R := by
    funext x
    simp only [T,R,B,meet,level,hits]
    split <;> grind
  have u : join R B = D := by
    funext x
    simp only [D,R,B,join,meet,level,hits]
    split <;> grind
  have v : meet R B = meet A R := by
    funext x
    simp only [R,B,meet,level]
    grind
  have a := sub T B
  have b := sub R B
  rw [e] at a
  rw [u,v] at b
  change h (join T (meet D A)) + h (join T (fun x => D x ∧ ¬ A x)) -
    (h T + h D) + h D + h (meet A R) ≤ h R + h B
  rw [left,right]
  omega

theorem telescope (h : Mask α → Nat) (sub : Submod h) (xs : List (Mask α))
    (A : Mask α) (n : Nat) :
    total (cut h (A::xs) A) n + total (fun j => h (level (A::xs) j)) n +
      h (meet A (level xs n)) ≤ total (fun j => h (level xs j)) n + h A := by
  induction n with
  | zero => simp [total,show meet A (level xs 0) = A by funext x; simp [meet,level]]
  | succ n ih =>
    have t := step h sub xs A n
    rw [total,total,total]
    omega

theorem top (xs : List (Mask α)) : level xs (xs.length+1) = fun _ => False := by
  funext x
  have b : hits xs x ≤ xs.length := by
    induction xs with
    | nil => simp [hits]
    | cons A xs ih => simp only [hits,List.length_cons]; split <;> omega
  simp [level]; omega

theorem insertBound (h : Mask α → Nat) (sub : Submod h) (zero : h (fun _ => False) = 0)
    (xs : List (Mask α)) (A : Mask α) :
    total (cut h (A::xs) A) (A::xs).length + cost h (A::xs) ≤ cost h xs + h A := by
  have t := telescope h sub xs A (xs.length+1)
  have endEq : total (fun j => h (level xs j)) (xs.length+1) = cost h xs := by
    rw [total,top,zero,Nat.add_zero]; rfl
  rw [endEq] at t
  change total (cut h (A::xs) A) (xs.length+1) + total (fun j => h (level (A::xs) j)) (xs.length+1) ≤ cost h xs + h A
  omega

theorem sortedCost (h : Mask α → Nat) (sub : Submod h) (zero : h (fun _ => False) = 0)
    (xs : List (Mask α)) : cost h xs ≤ load h xs := by
  induction xs with
  | nil => simp [load,cost,total]
  | cons A xs ih =>
    have := insertBound h sub zero xs A
    change cost h (A::xs) ≤ h A + load h xs
    omega

theorem savings (h : Mask α → Nat) (sub : Submod h) (zero : h (fun _ => False) = 0)
    (xs : List (Mask α)) (A : Mask α) (mem : A ∈ xs) :
    total (cut h xs A) xs.length + cost h xs ≤ load h xs := by
  obtain ⟨ys,zs,rfl⟩ := List.append_of_mem mem
  have eq : level (ys ++ A::zs) = level (A::(ys ++ zs)) := by
    funext j x
    unfold level
    have t : hits (ys ++ A::zs) x = hits (A::(ys ++ zs)) x := by
      simp only [hits]
      clear mem
      induction ys with
      | nil => simp [hits]
      | cons B ys ih => simp only [List.cons_append,hits] at *; omega
    rw [t]
  have cf : cut h (ys ++ A::zs) A = cut h (A::(ys ++ zs)) A := by
    funext j; unfold cut; rw [eq]
  have t := insertBound h sub zero (ys ++ zs) A
  have b := sortedCost h sub zero (ys ++ zs)
  unfold cost load at *
  rw [cf,eq]
  simp only [List.length_append,List.length_cons,List.map_append,List.sum_append,
    List.map_cons,List.sum_cons,Nat.add_succ,Nat.add_zero] at *
  omega

end
end LinearMatroid.MaskLayers
