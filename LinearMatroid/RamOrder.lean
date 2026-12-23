import LinearMatroid.RamBasic
import LinearMatroid.TwoOrder

/-!
Metered linked-list merge sort for the direct solver. The halves are made
by one traversal returning both the copied prefix and the shared tail.
In the unit-cost pointer model the caller supplies a one-step comparator.
The merge charges for its call in addition to recording one query in Work.

Each nonempty scan frame allows 16 operations for tag inspection, field
loads, call/return and successor. A split frame allows another 16 for the
counter test, decrement, and two fixed-size allocations. A merge frame
allows 48 for inspecting two cells, a branch, saving the unconsumed
pointer, call/return and building a cons and Work. Internal sort frames
allow 64 for branching, halving, saving pointers across calls, adding
counts and building the result. The charges include the stack, and use
the same bound on both arms of a comparison.
-/
namespace LinearMatroid.Ram
open Offline Comparison
open Two.Direct (Work order merge)

def scanLen : IDs → Run Nat
  | [] => ⟨0,8⟩
  | _::xs =>
    let t := scanLen xs
    ⟨t.val+1,t.steps+16⟩

theorem scanLen_spec (xs : IDs) :
    (scanLen xs).val = xs.length ∧ (scanLen xs).steps = 16*xs.length+8 := by
  induction xs <;> simp_all [scanLen,Nat.mul_add,Nat.add_assoc] <;> omega

def cutList : Nat → IDs → Run (IDs × IDs)
  | 0, xs => ⟨([],xs),12⟩
  | _+1, [] => ⟨([],[]),12⟩
  | k+1, x::xs =>
    let t := cutList k xs
    ⟨(x::t.val.1,t.val.2),t.steps+32⟩

theorem cutList_spec (k : Nat) (xs : IDs) :
    (cutList k xs).val = (xs.take k,xs.drop k) ∧
    (cutList k xs).steps ≤ 32*xs.length+12 := by
  induction k generalizing xs with
  | zero => simp [cutList]
  | succ k ih =>
    cases xs with
    | nil => simp [cutList]
    | cons x xs =>
      obtain ⟨e,h⟩ := ih xs
      simp [cutList,e]
      omega

private def merging (le : Oracle) : IDs → IDs → Run (Work IDs)
  | [], ys => ⟨⟨ys,0⟩,12⟩
  | xs, [] => ⟨⟨xs,0⟩,12⟩
  | x::xs, y::ys =>
    if le x y then
      let t := merging le xs (y::ys)
      ⟨⟨x::t.val.val,t.val.calls+1⟩,t.steps+48+1⟩
    else
      let t := merging le (x::xs) ys
      ⟨⟨y::t.val.val,t.val.calls+1⟩,t.steps+48+1⟩
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp

private theorem merging_spec (le : Oracle) (xs ys : IDs) :
    (merging le xs ys).val = merge le xs ys ∧
    (merge le xs ys).val.length = xs.length + ys.length ∧
    (merging le xs ys).steps ≤ 49*(xs.length+ys.length)+12 := by
  induction xs generalizing ys with
  | nil => simp [merging,merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merging,merge]
    | cons y ys jh =>
      rw [merging,merge]
      split
      · obtain ⟨e,l,c⟩ := ih (y::ys)
        simp only [e,List.length_cons] at *
        exact ⟨trivial,by omega,by omega⟩
      · obtain ⟨e,l,c⟩ := jh
        simp only [e,List.length_cons] at *
        exact ⟨trivial,by omega,by omega⟩

/-- The scan, split, and merge above are the only list traversals
within a recursive frame. The measure is erased by Lean. -/
def sort (le : Oracle) (xs : IDs) : Run (Work IDs) :=
  let n := scanLen xs
  if n.val ≤ 1 then ⟨⟨xs,0⟩,n.steps+16⟩ else
    let pair := cutList (n.val/2) xs
    let a := sort le pair.val.1
    let b := sort le pair.val.2
    let p := merging le a.val.val b.val.val
    ⟨⟨p.val.val,a.val.calls+b.val.calls+p.val.calls⟩,
      n.steps+pair.steps+a.steps+b.steps+p.steps+64⟩
termination_by xs.length
decreasing_by
  all_goals
    simp only [n,fun ys => (scanLen_spec ys).1,fun k ys => (cutList_spec k ys).1,
      List.length_take,List.length_drop] at *
    omega

private theorem combine {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1000*(a+1)^2 + 1000*(b+1)^2 + 97*(a+b) + 96 ≤ 1000*(a+b+1)^2 := by
  have h := Nat.mul_le_mul_left a hb
  have h' := Nat.mul_le_mul_right b ha
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm b a] at *
  omega

private theorem sort_spec (le : Oracle) (xs : IDs) :
    (sort le xs).val = order le xs ∧
    (order le xs).val.length = xs.length ∧
    (sort le xs).steps ≤ 1000*(xs.length+1)^2 := by
  by_cases short : xs.length ≤ 1
  ·
    rw [sort,order]
    simp only [(scanLen_spec xs).1,(scanLen_spec xs).2,short,ite_true]
    have h : 1 ≤ (xs.length+1)^2 := Nat.pow_pos (by omega)
    exact ⟨trivial,trivial,by omega⟩
  · let k := xs.length/2
    have ih := sort_spec le (xs.take k)
    have jh := sort_spec le (xs.drop k)
    obtain ⟨ea,la,ca⟩ := ih
    obtain ⟨eb,lb,cb⟩ := jh
    obtain ⟨ep,lp,cp⟩ := merging_spec le (order le (xs.take k)).val (order le (xs.drop k)).val
    obtain ⟨eq,cq⟩ := cutList_spec k xs
    have total : (xs.take k).length + (xs.drop k).length = xs.length := by simp [k]; omega
    have lim := combine (a:=(xs.take k).length) (b:=(xs.drop k).length)
      (by simp [k]; omega) (by simp [k]; omega)
    rw [total] at lim
    change (order le (xs.take k)).val.length = _ at la
    change (order le (xs.drop k)).val.length = _ at lb
    rw [la,lb,total] at lp cp
    rw [sort,order]
    unfold k at *
    simp only [(scanLen_spec xs).1,(scanLen_spec xs).2,short,ite_false,eq,ea,eb,ep]
    exact ⟨trivial,lp,by omega⟩
termination_by xs.length
decreasing_by all_goals simp; omega

theorem sort_val (le : Oracle) (xs : IDs) : (sort le xs).val = order le xs :=
  (sort_spec le xs).1

theorem order_length (le : Oracle) (xs : IDs) : (order le xs).val.length = xs.length :=
  (sort_spec le xs).2.1

theorem sort_steps_sq (le : Oracle) (xs : IDs) :
    (sort le xs).steps ≤ 1000*(xs.length+1)^2 :=
  (sort_spec le xs).2.2

theorem sort_steps (le : Oracle) (xs : IDs) :
    (sort le xs).steps ≤ 1000*(xs.length+1)^3 :=
  Nat.le_trans (sort_steps_sq le xs)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

end LinearMatroid.Ram
