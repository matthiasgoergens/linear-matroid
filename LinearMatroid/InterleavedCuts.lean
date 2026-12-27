import LinearMatroid.BracketRadius
import LinearMatroid.RobustReplay

/-! Interleaving tuples. The counting statements use an equiprobable
list of outcomes, allowing repeats for arbitrary rational laws. -/

namespace LinearMatroid.InterleavedCuts
open RobustReplay

def Interlaces (m : Nat) (x y : Nat → Nat) :=
  (∀ i < m, x i < y i) ∧ (∀ i, i+1 < m → y i < x (i+1))

def Box (m : Nat) (x : Nat → Nat) (i p : Nat) :=
  x i ≤ p ∧ p ≤ x (m-1-i)

theorem cross {m : Nat} {x y : Nat → Nat} (h : Interlaces m x y)
    {i : Nat} (depth : 2*i+2 < m) (p : Nat) :
    (Box m x (i+1) p → Box m y i p) ∧
    (Box m y (i+1) p → Box m x i p) := by
  have a := h.1 i (by omega)
  have b := h.2 i (by omega)
  have c := h.1 (i+1) (by omega)
  have d := h.1 (m-1-i) (by omega)
  have e := h.2 (m-1-(i+1)) (by omega)
  rw [show m-1-(i+1)+1 = m-1-i by omega] at e
  have f := h.1 (m-1-(i+1)) (by omega)
  unfold Box
  omega

variable {α β : Type}

/-- Same CDF bucket at two probes bounds the number of samples
falling in the open-left, closed-right gap. -/
theorem gap (ys : List Nat) (l u k : Nat) (le : l ≤ u)
    (close : hits ys (fun y => decide (y ≤ u)) ≤
      hits ys (fun y => decide (y ≤ l)) + k) :
    hits ys (fun y => decide (l < y ∧ y ≤ u)) ≤ k := by
  have eq : hits ys (fun y => decide (y ≤ u)) =
      hits ys (fun y => decide (y ≤ l)) +
      hits ys (fun y => decide (l < y ∧ y ≤ u)) := by
    clear close; induction ys with
    | nil => rfl
    | cons x xs ih =>
      unfold hits at *
      simp only [List.countP_cons,decide_eq_true_eq]
      split <;> split <;> split <;> omega
  omega

/-- A clique gets b common sites. Its selected vertices with
distinct private neighbourhoods can use at most b of them. -/
theorem private_count (xs : List α) (sites : List Nat)
    (near : α → Nat → Bool)
    (sep : ∀ p ∈ sites, hits xs (fun x => near x p) ≤ 1) :
    hits xs (fun x => sites.any (near x)) ≤ sites.length := by
  let good := xs.filter (fun x => sites.any (near x))
  have h := erased good sites near 1 (by
    intro x hx
    exact List.any_eq_true.mp (List.mem_filter.mp hx).2) (by
    intro p hp
    apply Nat.le_trans _ (sep p hp)
    unfold hits
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
    exact (List.Sublist.filter _ List.filter_sublist).length_le)
  simpa [good,hits,List.countP_eq_length_filter] using h

/-- Every retained vertex is either covered locally or leaks into
a gap. Sum the local bound by outcome and the leak bound by vertex. -/
theorem clique_bill (xs : List α) (ws : List β) (keep localHit : α → β → Bool)
    (b e : Nat)
    (localCap : ∀ w ∈ ws, hits xs (fun x => localHit x w) ≤ b)
    (leak : ∀ x ∈ xs, hits ws (fun w => keep x w && !localHit x w) ≤ e) :
    (xs.map fun x => hits ws (keep x)).sum ≤ ws.length*b + xs.length*e := by
  have h := cap ws (fun w => hits xs (fun x => localHit x w)) b localCap
  rw [← swap xs ws localHit] at h
  have point (x : α) : hits ws (keep x) ≤ hits ws (localHit x) +
      hits ws (fun w => keep x w && !localHit x w) := by
    clear h leak localCap
    induction ws with
    | nil => simp [hits]
    | cons w ws ih =>
      unfold hits at *
      cases a : keep x w <;> cases c : localHit x w <;>
        simp [a,c] <;> omega
  clear localCap
  suffices aux : (xs.map fun x => hits ws (keep x)).sum ≤
      (xs.map fun x => hits ws (localHit x)).sum + xs.length*e by omega
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := point x
    have := leak x (by simp)
    specialize ih (fun y hy => leak y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega





/-- Cells identified by their priority ranks. If neither endpoint
changes its favourite, both favourites must agree. -/
theorem stable {A B A' B' : Nat → Prop} {x y : Nat}
    (left : ∀ i, A' i → B i) (right : ∀ i, B' i → A i)
    (a : A' x) (b : B' y)
    (bestA : ∀ i, A i → x ≤ i) (bestB : ∀ i, B i → y ≤ i) : x = y :=
  Nat.le_antisymm (bestA y (right y b)) (bestB x (left x a))

/-- Some time slice loses no more than the average switch count. -/
theorem slice {α : Type} (xs : List α) (times : List Nat)
    (nonempty : times ≠ []) (change : α → Nat → Bool) :
    ∃ t ∈ times, times.length * hits xs (fun x => change x t) ≤
      (xs.map fun x => hits times (change x)).sum := by
  rw [swap xs times change]
  let f := fun t => hits xs (fun x => change x t)
  have least : ∃ t ∈ times, ∀ j ∈ times, f t ≤ f j := by
    induction times with
    | nil => contradiction
    | cons t ts ih =>
      by_cases e : ts = []
      · subst ts; exact ⟨t,by simp⟩
      obtain ⟨j,m,h⟩ := ih e
      by_cases le : f t ≤ f j
      · refine ⟨t,by simp,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|k
        · exact Nat.le_refl _
        · exact Nat.le_trans le (h i k)
      · refine ⟨j,by simp [m],?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|k
        · omega
        · exact h i k
  obtain ⟨t,m,h⟩ := least
  refine ⟨t,m,?_⟩
  change times.length * f t ≤ (times.map f).sum
  clear nonempty m
  induction times with
  | nil => simp
  | cons u us ih =>
    have := h u (by simp)
    specialize ih (fun i k => h i (by simp [k]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
    omega


end LinearMatroid.InterleavedCuts
