import Std

/-! Deleting vertices to make one shore have degree at most two.
Lists are indexed by occurrence. No decidable equality is required. -/
namespace LinearMatroid.FourPaths
variable {α β : Type}

def tot (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with
    | nil => simp [tot]
    | cons y ys ih => simp [tot] at *; omega
  | cons x xs ih =>
    simp only [tot,List.map_cons,List.sum_cons] at *
    rw [ih]
    clear ih
    induction ys <;> simp [*] <;> omega

def degree (e : α → β → Bool) (ys : List β) (x : α) :=
  tot ys fun y => if e x y then 1 else 0

def potential (d : Nat) := if 3 ≤ d then d - 1 else 0
def bad (d : Nat) := if 3 ≤ d then 1 else 0
def dropFee (d : Nat) := if d = 3 then 2 else if 4 ≤ d then 1 else 0
def share (d : Nat) := if d = 3 then 5 else if 4 ≤ d then 2 else 0

def value (e : α → β → Bool) (xs : List α) (ys : List β) :=
  tot xs fun x => potential (degree e ys x)
def overflow (e : α → β → Bool) (xs : List α) (ys : List β) :=
  tot xs fun x => bad (degree e ys x)

def fee (e : α → β → Bool) (xs : List α) (ys : List β) (y : β) :=
  tot xs fun x => if e x y then dropFee (degree e ys x) else 0

theorem dec (e : α → β → Bool) (xs : List α) (l r : List β) (y : β) :
    value e xs (l ++ r) + fee e xs (l ++ y :: r) y ≤ value e xs (l ++ y :: r) := by
  induction xs with
  | nil => simp [value,fee,tot]
  | cons x xs ih =>
    have localCost : potential (degree e (l ++ r) x) +
        (if e x y then dropFee (degree e (l ++ y :: r) x) else 0) ≤
        potential (degree e (l ++ y :: r) x) := by
      cases h : e x y <;> simp [degree,tot,h,potential,dropFee] <;> grind
    simp only [value,fee,tot,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem column (e : α → β → Bool) (xs : List α) (ys : List β) (y : β)
    (small : fee e xs ys y ≤ 3) :
    tot xs (fun x => if e x y then share (degree e ys x) else 0) ≤ 7 := by
  have h : ∀ l : List α, 2 * tot l (fun x => if e x y then share (degree e ys x) else 0)
      ≤ 5 * fee e l ys y := by
    intro l
    induction l with
    | nil => simp [fee,tot]
    | cons x t ih =>
      simp only [fee,tot,List.map_cons,List.sum_cons] at ih ⊢
      unfold share dropFee at *
      grind
  specialize h xs
  omega

theorem terminal (e : α → β → Bool) (xs : List α) (ys : List β)
    (stop : ∀ y ∈ ys, fee e xs ys y ≤ 3) :
    29 * overflow e xs ys ≤ 7 * (value e xs ys + ys.length) := by
  let f := fun x y => if e x y then share (degree e ys x) else 0
  have cols : ∀ l : List β, (∀ y ∈ l, fee e xs ys y ≤ 3) →
      tot l (fun y => tot xs (fun x => f x y)) ≤ 7 * l.length := by
    intro l
    induction l with
    | nil => simp [tot]
    | cons y t ih =>
      intro h
      have a : tot xs (fun x => f x y) ≤ 7 := column e xs ys y (h y (by simp))
      specialize ih (fun z m => h z (by simp [m]))
      rw [List.length_cons]
      simp only [tot,List.map_cons,List.sum_cons] at a ih ⊢
      omega
  have rows : ∀ l : List α, 29 * overflow e l ys ≤
      7 * value e l ys + tot l (fun x => tot ys (f x)) := by
    intro l
    induction l with
    | nil => simp [overflow,value,tot]
    | cons x t ih =>
      have eq : ∀ s : List β, tot s (f x) = degree e s x * share (degree e ys x) := by
        intro s
        induction s with
        | nil => simp [degree,tot]
        | cons y s step =>
          cases h : e x y <;> simp [tot,degree,f,h,Nat.add_mul] at * <;> omega
      have unit : 29 * bad (degree e ys x) ≤ 7 * potential (degree e ys x) + tot ys (f x) := by
        rw [eq]
        unfold bad potential share
        split <;> split <;> try split
        all_goals omega
      simp only [overflow,value,tot,List.map_cons,List.sum_cons] at unit ih ⊢
      omega
  specialize rows xs
  rw [swap] at rows
  specialize cols ys stop
  omega

/-- Pay once per omitted opposite vertex and once per target
still having degree at least three. -/
theorem prune (e : α → β → Bool) (xs : List α) (ys : List β) :
    ∃ zs : List β, zs.Sublist ys ∧
      29 * (ys.length - zs.length + overflow e xs zs) ≤
        7 * (value e xs ys + ys.length) := by
  by_cases stop : ∀ y ∈ ys, fee e xs ys y ≤ 3
  · exact ⟨ys, List.Sublist.refl _, by simpa using terminal e xs ys stop⟩
  obtain ⟨y,h⟩ := Classical.not_forall.mp stop
  obtain ⟨m,large⟩ := Classical.not_imp.mp h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  obtain ⟨zs,sub,cost⟩ := prune e xs (l ++ r)
  have drop : (l ++ r).Sublist (l ++ y :: r) :=
    List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons y (List.Sublist.refl _))
  refine ⟨zs,sub.trans drop,?_⟩
  have d := dec e xs l r y
  have le := sub.length_le
  simp only [List.length_append,List.length_cons] at cost le ⊢
  omega
termination_by ys.length
decreasing_by subst_vars; simp

def edges (e : α → β → Bool) (xs : List α) (ys : List β) :=
  tot xs (degree e ys)

theorem budget (e : α → β → Bool) (xs : List α) (ys : List β)
    (live : ∀ x ∈ xs, 1 ≤ degree e ys x) :
    value e xs ys + xs.length ≤ edges e xs ys := by
  induction xs with
  | nil => simp [value,edges,tot]
  | cons x xs ih =>
    have u := live x (by simp)
    specialize ih (fun z m => live z (by simp [m]))
    have a : potential (degree e ys x) + 1 ≤ degree e ys x := by unfold potential; grind
    simp only [value,edges,tot,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

def pays (e : α → β → Bool) (xs : List α) (ys : List β) (m : Nat) :=
  ∃ zs : List β, zs.Sublist ys ∧
    29 * (ys.length - zs.length + overflow e xs zs) ≤ 7 * m

/-- After ignoring isolated vertices, choose the larger shore as
target. Either polarity of the two-forest solver is available. -/
theorem eitherSide (e : α → β → Bool) (xs : List α) (ys : List β)
    (left : ∀ x ∈ xs, 1 ≤ degree e ys x)
    (right : ∀ y ∈ ys, 1 ≤ degree (flip e) xs y) :
    pays e xs ys (edges e xs ys) ∨ pays (flip e) ys xs (edges e xs ys) := by
  by_cases h : ys.length ≤ xs.length
  · obtain ⟨zs,s,c⟩ := prune e xs ys
    have b := budget e xs ys left
    exact .inl ⟨zs,s,by omega⟩
  · obtain ⟨zs,s,c⟩ := prune (flip e) ys xs
    have b := budget (flip e) ys xs right
    have eq : edges e xs ys = edges (flip e) ys xs :=
      swap xs ys (fun x y => if e x y then 1 else 0)
    exact .inr ⟨zs,s,by omega⟩

end LinearMatroid.FourPaths
