import LinearMatroid.Comparison
import LinearMatroid.TwoFacts

/-! Bounded local sorting for the executable two-ended solver. Only
merge asks a comparison. All further local work can reuse positions. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

structure Work (α : Type) where
  val : α
  calls : Nat

def merge (le : Oracle) : IDs → IDs → Work IDs
  | [], ys => ⟨ys,0⟩
  | xs, [] => ⟨xs,0⟩
  | x::xs, y::ys =>
    if le x y then
      let p := merge le xs (y::ys)
      ⟨x::p.val,p.calls+1⟩
    else
      let p := merge le (x::xs) ys
      ⟨y::p.val,p.calls+1⟩
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp

def order (le : Oracle) (xs : IDs) : Work IDs :=
  if xs.length ≤ 1 then ⟨xs,0⟩ else
    let k := xs.length/2
    let a := order le (xs.take k)
    let b := order le (xs.drop k)
    let p := merge le a.val b.val
    ⟨p.val,a.calls+b.calls+p.calls⟩
termination_by xs.length
decreasing_by all_goals simp; omega

variable {le : Oracle} {w : Weight}

private theorem merge_spec (xs ys : IDs) (r : Represents (xs ++ ys) le w) :
    (merge le xs ys).val = List.merge xs ys (fun x y => decide (w x ≤ w y)) ∧
    (merge le xs ys).calls ≤ xs.length + ys.length - 1 := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge]
    | cons y ys jh =>
      have xy := r x (by simp) y (by simp)
      rw [merge,List.merge]
      simp only [xy,decide_eq_true_eq]
      split
      · have sub : xs ++ y::ys ⊆ (x::xs) ++ y::ys := by intro u; simp; grind
        obtain ⟨e,b⟩ := ih (y::ys) (fun i hi j hj => r i (sub hi) j (sub hj))
        simp only [e,List.length_cons] at *
        exact ⟨trivial,by omega⟩
      · have sub : (x::xs) ++ ys ⊆ (x::xs) ++ y::ys := by intro u; simp; grind
        obtain ⟨e,b⟩ := jh (fun i hi j hj => r i (sub hi) j (sub hj))
        simp only [e,List.length_cons] at *
        exact ⟨trivial,by omega⟩

/-- At most d merge levels. Every internal merge of m labels costs
at most m-1 comparisons. There are n-1 internal merges if n is positive. -/
theorem order_spec (xs : IDs) (r : Represents xs le w) {d : Nat} (small : xs.length ≤ 2^d) :
    let a := order le xs
    a.val.Perm xs ∧ a.calls + xs.length ≤ d*xs.length + 1 ∧
      a.val.Pairwise (fun i j => w i ≤ w j) ∧
      (2^(d-1) ≤ xs.length → a.calls + 2^d ≤ d*xs.length + 1) := by
  induction d generalizing xs with
  | zero =>
    rw [Nat.pow_zero] at small
    match xs with
    | [] => simp [order]
    | [x] => simp [order]
    | _::_::_ => simp at small
  | succ d ih =>
    rw [order]
    split
    next short =>
      match xs with
      | [] =>
        have := Nat.pow_pos (n:=d) (show 0 < 2 by decide)
        simp [Nat.not_le.mpr this]
      | [x] =>
        cases d with
        | zero => simp
        | succ n =>
          have h : 1 < 2^(n+1) := Nat.one_lt_pow (by omega) (by decide)
          simp [Nat.not_le.mpr h]
      | _::_::_ => simp at short
    next long =>
      let k := xs.length/2
      have len : (xs.take k).length + (xs.drop k).length = xs.length := by
        simp [k]; omega
      rw [Nat.pow_succ] at small
      have a := (List.take_sublist k xs).subset
      have b := (List.drop_sublist k xs).subset
      obtain ⟨pa,ca,sa,fa⟩ := ih (xs.take k) (fun i hi j hj => r i (a hi) j (a hj))
        (by simp [k]; omega)
      obtain ⟨pb,cb,sb,fb⟩ := ih (xs.drop k) (fun i hi j hj => r i (b hi) j (b hj))
        (by simp [k]; omega)
      have p := pa.append pb
      rw [List.take_append_drop] at p
      obtain ⟨e,c⟩ := merge_spec _ _ (le:=le) (w:=w)
        (fun i hi j hj => r i (p.subset hi) j (p.subset hj))
      unfold k at *
      simp only [e]
      refine ⟨List.Perm.trans (List.merge_perm_append _) p,?_,?_,?_⟩
      · rw [pa.length_eq,pb.length_eq,len] at c
        rw [Nat.succ_mul]
        have both := Nat.add_le_add ca cb
        rw [Nat.add_add_add_comm, Nat.add_add_add_comm (d * _) 1, ←Nat.mul_add,len] at both
        omega
      · have z := List.pairwise_merge (le:=fun i j => decide (w i ≤ w j))
          (by intros; simp_all only [decide_eq_true_eq]; omega)
          (by intros; simp; omega) _ _ (sa.imp (by simp)) (sb.imp (by simp))
        exact z.imp (fun h => of_decide_eq_true h)
      · intro large
        rw [Nat.add_sub_cancel] at large
        have lo : 2^(d-1) ≤ xs.length / 2 := by
          cases d with
          | zero => simp; omega
          | succ d => rw [Nat.pow_succ] at large; rw [Nat.add_sub_cancel]; omega
        specialize fa (by rw [List.length_take]; omega)
        specialize fb (by rw [List.length_drop]; omega)
        rw [pa.length_eq,pb.length_eq,len] at c
        have both := Nat.add_le_add fa fb
        rw [Nat.add_add_add_comm, Nat.add_add_add_comm (d * _) 1, ←Nat.mul_add,len] at both
        rw [Nat.succ_mul,Nat.pow_succ]
        omega

/-- Extend local positions to a strict order on all labels. No input
weight is available here. -/
def positions (ys : IDs) : Weight := fun x =>
  if x ∈ ys then ys.idxOf x else ys.length+x

theorem strict (ys : IDs) : injective (positions ys) := by
  intro x y e
  by_cases hx : x ∈ ys <;> by_cases hy : y ∈ ys <;> simp [positions,hx,hy] at e
  · have i := List.idxOf_lt_length_of_mem hx
    have j := List.idxOf_lt_length_of_mem hy
    have a := List.getElem_idxOf i
    simp only [e] at a
    exact a.symm.trans (List.getElem_idxOf j)
  · have := List.idxOf_lt_length_of_mem hx; omega
  · have := List.idxOf_lt_length_of_mem hy; omega
  · exact e

theorem local_order_tight {xs : IDs} (r : Represents xs le w)
    (inj : injective w) {d : Nat} (small : xs.length ≤ 2^d) :
    let a := order le xs
    a.calls ≤ (d-1)*xs.length + 1 ∧ agrees (positions a.val) w xs := by
  obtain ⟨p,c,s,_⟩ := order_spec xs r small
  constructor
  · rw [Nat.sub_mul,Nat.one_mul]; omega
  intro x hx y hy
  have mx := p.symm.subset hx
  have my := p.symm.subset hy
  simp only [positions,mx,my,ite_true]
  have i := List.idxOf_lt_length_of_mem mx
  have j := List.idxOf_lt_length_of_mem my
  have h := List.pairwise_iff_getElem.mp s
  by_cases e : x = y
  · simp [e]
  have ne : (order le xs).val.idxOf x ≠ (order le xs).val.idxOf y := by
    intro eq
    have a := List.getElem_idxOf i
    simp only [eq] at a
    exact e (a.symm.trans (List.getElem_idxOf j))
  have diff : w x ≠ w y := fun eq => e (inj _ _ eq)
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have z := h _ _ i j lt
    rw [List.getElem_idxOf,List.getElem_idxOf] at z
    omega
  · have z := h _ _ j i lt
    rw [List.getElem_idxOf,List.getElem_idxOf] at z
    omega

theorem local_order {xs : IDs} (r : Represents xs le w)
    (inj : injective w) {d : Nat} (small : xs.length ≤ 2^d) :
    let a := order le xs
    a.calls ≤ d*xs.length ∧ agrees (positions a.val) w xs := by
  refine ⟨?_,(local_order_tight r inj small).2⟩
  cases xs with
  | nil => simp [order]
  | cons x xs =>
    have c := (order_spec _ r small).2.1
    rw [List.length_cons] at c ⊢
    omega

theorem local_order_affine {xs : IDs} (r : Represents xs le w)
    (inj : injective w) {d : Nat} (lo : 2^(d-1) ≤ xs.length) (hi : xs.length ≤ 2^d) :
    let a := order le xs
    a.calls + 2^d ≤ d*xs.length + 1 ∧ agrees (positions a.val) w xs :=
  ⟨(order_spec xs r hi).2.2.2 lo,(local_order_tight r inj hi).2⟩

end LinearMatroid.Two.Direct
