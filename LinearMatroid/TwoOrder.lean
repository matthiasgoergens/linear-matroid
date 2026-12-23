import LinearMatroid.Comparison
import LinearMatroid.TwoFacts

/-! Bounded local sorting for the executable two-ended solver. Only
insert asks a comparison. All further local work can reuse positions. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison

structure Work (α : Type) where
  val : α
  calls : Nat

def insert (le : Oracle) (x : Nat) : IDs → Work IDs
  | [] => ⟨[x],0⟩
  | y::ys =>
    if le x y then ⟨x::y::ys,1⟩ else
      let p := insert le x ys
      ⟨y::p.val,p.calls+1⟩

def order (le : Oracle) : IDs → Work IDs
  | [] => ⟨[],0⟩
  | x::xs =>
    let tail := order le xs
    let p := insert le x tail.val
    ⟨p.val,tail.calls+p.calls⟩

variable {le : Oracle} {w : Weight}

private theorem ins (x : Nat) (xs : IDs) (r : Represents (x::xs) le w)
    (sort : xs.Pairwise (fun i j => w i ≤ w j)) :
    let a := insert le x xs
    a.val.Perm (x::xs) ∧ a.calls ≤ xs.length ∧ a.val.Pairwise (fun i j => w i ≤ w j) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    have xy := r x (by simp) y (by simp)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sort
    rw [insert]
    split
    next h =>
      refine ⟨.refl _,by simp,List.pairwise_cons.mpr ⟨?_,sort⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact xy.mp h
      · exact Nat.le_trans (xy.mp h) (first _ m)
    next h =>
      have sub : x::ys ⊆ x::y::ys := by intro i; simp; grind
      obtain ⟨p,b,s⟩ := ih (fun i hi j hj => r i (sub hi) j (sub hj)) tail
      refine ⟨(p.cons y).trans (.swap _ _ _),Nat.succ_le_succ b,List.pairwise_cons.mpr ⟨?_,s⟩⟩
      intro z hz
      rcases List.mem_cons.mp (p.subset hz) with rfl|m
      · exact Nat.le_of_not_ge (mt xy.mpr h)
      · exact first _ m

theorem order_spec (xs : IDs) (r : Represents xs le w) :
    let a := order le xs
    a.val.Perm xs ∧ 2*a.calls ≤ xs.length*(xs.length-1) ∧
      a.val.Pairwise (fun i j => w i ≤ w j) := by
  induction xs with
  | nil => simp [order]
  | cons x xs ih =>
    obtain ⟨p,b,s⟩ := ih (fun i hi j hj => r i (.tail _ hi) j (.tail _ hj))
    have sub := (p.cons x).subset
    obtain ⟨q,d,t⟩ := ins x _ (fun i hi j hj => r i (sub hi) j (sub hj)) s
    rw [order]
    refine ⟨q.trans (p.cons x),?_,t⟩
    rw [p.length_eq] at d
    simp only [List.length_cons,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_sub,Nat.mul_one] at b
    have := Nat.le_mul_self xs.length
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

theorem local_order {B : Nat} {xs : IDs} (r : Represents xs le w)
    (inj : injective w) (small : xs.length ≤ 2*B) :
    let a := order le xs
    a.calls ≤ B*xs.length ∧ agrees (positions a.val) w xs := by
  obtain ⟨p,c,s⟩ := order_spec xs r
  constructor
  · have b := Nat.mul_le_mul_left xs.length (show xs.length-1 ≤ 2*B by omega)
    rw [Nat.mul_comm xs.length (2*B),Nat.mul_assoc] at b
    omega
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

end LinearMatroid.Two.Direct
