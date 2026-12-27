import LinearMatroid.BlindReplay

/-! A bounded-load list of proxy witnesses survives post-sampling erasures. -/
namespace LinearMatroid.RobustReplay

variable {α β : Type}

def hits (xs : List α) (f : α → Bool) : Nat := xs.countP f

theorem swap (xs : List α) (ys : List β) (e : α → β → Bool) :
    (xs.map fun x => hits ys (e x)).sum =
    (ys.map fun y => hits xs (fun x => e x y)).sum := by
  unfold hits
  induction xs with
  | nil =>
    simp
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [List.map_cons,List.sum_cons, Nat.zero_add, ← ih]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.countP_cons,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons,List.countP_cons]
      omega

theorem cap (xs : List α) (f : α → Nat) (k : Nat)
    (le : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := le x (by simp)
    specialize ih (fun a ha => le a (by simp [ha]))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Names in ys have been erased. Every newly missed request lost
a sampled witness there, irrespective of how the names were chosen. -/
theorem erased (xs : List α) (ys : List β) (e : α → β → Bool) (k : Nat)
    (lost : ∀ x ∈ xs, ∃ y ∈ ys, e x y = true)
    (load : ∀ y ∈ ys, hits xs (fun x => e x y) ≤ k) :
    xs.length ≤ ys.length*k := by
  have bound := cap ys (fun y => hits xs (fun x => e x y)) k load
  rw [← swap xs ys e] at bound
  apply Nat.le_trans _ bound
  clear bound load
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,h⟩ := lost x (by simp)
    specialize ih (fun a ha => lost a (by simp [ha]))
    have nz : hits ys (e x) ≠ 0 := fun z => List.countP_eq_zero.mp z y hy h
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Full proxies are the only ones unavailable to a greedy list. -/
theorem saturated (xs : List α) (ys : List β) (e : α → β → Bool) (d k : Nat)
    (full : ∀ y ∈ ys, hits xs (fun x => e x y) = k)
    (degree : ∀ x ∈ xs, hits ys (e x) ≤ d) :
    ys.length*k ≤ xs.length*d := by
  have bound := cap xs (fun x => hits ys (e x)) d degree
  rw [swap xs ys e] at bound
  apply Nat.le_trans _ bound
  clear bound degree
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have h := full y (by simp)
    specialize ih (fun a ha => full a (by simp [ha]))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end LinearMatroid.RobustReplay
