import Std

/-! A suffix tree classifies rows after the first small cell.
The compatibility predicate says a row is within tolerance of a report.
The row list can have multiplicities. -/
namespace LinearMatroid.LastBit

inductive Tree (α β : Type) where
  | stop (report : β)
  | ask (test : α → Bool) (yes no : Tree α β)

variable {α β : Type}

def run : Tree α β → α → β
  | .stop b, _ => b
  | .ask q l r, x => if q x then run l x else run r x

def leaves : Tree α β → Nat
  | .stop _ => 1
  | .ask _ l r => leaves l + leaves r

def depth : Tree α β → Nat
  | .stop _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

theorem binary (t : Tree α β) : leaves t ≤ 2 ^ depth t := by
  induction t with
  | stop => simp [leaves, depth]
  | ask q l r il ir =>
    have hl := Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.le_max_left (depth l) (depth r))
    have hr := Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.le_max_right (depth l) (depth r))
    rw [leaves, depth, Nat.pow_succ]
    omega

/-- Select disjoint pairs of rows that could share a report, skipping
unmatched rows. Permutations let us concatenate matchings from children. -/
inductive Packing (ok : α → β → Bool) : List α → Nat → Prop where
  | empty : Packing ok [] 0
  | skip {xs k} (x) : Packing ok xs k → Packing ok (x :: xs) k
  | pair {xs k x y} (b : β) : ok x b → ok y b → Packing ok xs k →
      Packing ok (x :: y :: xs) (k+1)
  | perm {xs ys k} : xs.Perm ys → Packing ok xs k → Packing ok ys k

variable {ok : α → β → Bool}

theorem join {xs ys k j} (a : Packing ok xs k) (b : Packing ok ys j) :
    Packing ok (xs ++ ys) (k+j) := by
  induction a with
  | empty => simpa using b
  | skip x _ ih => exact .skip x ih
  | pair z hx hy _ ih =>
    rw [Nat.add_right_comm]
    exact .pair z hx hy ih
  | perm p _ ih => exact .perm (p.append_right _) ih

theorem same (b : β) (xs : List α) :
    ∃ k, Packing ok xs k ∧ (xs.filter (fun x => ok x b)).length ≤ 1+2*k := by
  let p := fun x => ok x b
  let rec all (ys : List α) (h : ∀ y ∈ ys, p y = true) :
      ∃ k, Packing ok ys k ∧ ys.length ≤ 1+2*k := by
    match ys with
    | [] => exact ⟨0, .empty, by simp⟩
    | [x] => exact ⟨0, .skip x .empty, by simp⟩
    | x :: y :: zs =>
      obtain ⟨k, a, c⟩ := all zs (fun z hz => h z (by simp [hz]))
      exact ⟨k+1, .pair b (h x (by simp)) (h y (by simp)) a, by simp; omega⟩
  obtain ⟨k, a, c⟩ := all (xs.filter p) (fun _ h => (List.mem_filter.mp h).2)
  have zero (ys : List α) : Packing ok ys 0 := by
    induction ys with
    | nil => exact .empty
    | cons x _ ih => exact .skip x ih
  exact ⟨k, .perm (List.filter_append_perm p xs) (join a (zero _)), c⟩

theorem extract (t : Tree α β) (xs : List α) :
    ∃ k, Packing ok xs k ∧
      (xs.filter (fun x => ok x (run t x))).length ≤ leaves t + 2*k := by
  induction t generalizing xs with
  | stop b => exact same b xs
  | ask q l r il ir =>
    obtain ⟨i,a,u⟩ := il (xs.filter q)
    obtain ⟨j,b,v⟩ := ir (xs.filter (fun x => !q x))
    refine ⟨i+j, .perm (List.filter_append_perm q xs) (join a b), ?_⟩
    have count : (xs.filter (fun x => ok x (run (.ask q l r) x))).length =
        ((xs.filter q).filter (fun x => ok x (run l x))).length +
        ((xs.filter (fun x => !q x)).filter (fun x => ok x (run r x))).length := by
      clear a b u v
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases h : q x <;> simp only [List.filter_cons, run, h, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at * <;> split <;>
          simp_all <;> omega
    rw [count, leaves]
    omega

end LinearMatroid.LastBit
