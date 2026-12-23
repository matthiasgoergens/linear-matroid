import LinearMatroid.RamOrder
import LinearMatroid.TwoCompileHeap

/-! Bag operations with cached positions. A key read is a call to the
local index, with a budget of one million RAM instructions per lookup.
The bounds here use this interface and never consult the original oracle.
In particular each Boolean comparator call in the inner sort can cost
two such lookups and a comparison. -/
namespace LinearMatroid.Ram
open Offline Comparison Two
open TwoHeap (Bags reference BagIds sorted)

private theorem merge_eq (le : Oracle) (xs ys : IDs) :
    (Direct.merge le xs ys).val = List.merge xs ys le := by
  induction xs generalizing ys with
  | nil => simp [Direct.merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [Direct.merge]
    | cons y ys jh =>
      rw [Direct.merge,List.merge]
      split <;> simp only [ih,jh]

/-- Use the ceiling half on the left to match List.mergeSort for all
inputs including duplicates. The copied prefix and shared tail are made
in one pass as in Ram.sort. Each comparator is one unit at this layer. -/
private def stable (le : Oracle) (xs : IDs) : Run IDs :=
  let n := scanLen xs
  if n.val ≤ 1 then ⟨xs,n.steps+16⟩ else
    let pair := cutList ((n.val+1)/2) xs
    let a := stable le pair.val.1
    let b := stable le pair.val.2
    let p := merging le a.val b.val
    ⟨p.val.val,n.steps+pair.steps+a.steps+b.steps+p.steps+64⟩
termination_by xs.length
decreasing_by
  all_goals
    simp only [n,fun ys => (scanLen_spec ys).1,fun k ys => (cutList_spec k ys).1,
      List.length_take,List.length_drop] at *
    omega

private theorem stable_spec (le : Oracle) (xs : IDs) :
    (stable le xs).val = xs.mergeSort le ∧ (stable le xs).steps ≤ 1000*(xs.length+1)^2 := by
  by_cases short : xs.length ≤ 1
  · rw [stable]
    simp only [(scanLen_spec xs).1,(scanLen_spec xs).2,short,ite_true]
    have h : 1 ≤ (xs.length+1)^2 := Nat.pow_pos (by omega)
    refine ⟨?_,by omega⟩
    match xs with
    | [] => simp
    | [x] => simp
    | _::_::_ => simp at short
  · let k := (xs.length+1)/2
    obtain ⟨ea,ca⟩ := stable_spec le (xs.take k)
    obtain ⟨eb,cb⟩ := stable_spec le (xs.drop k)
    obtain ⟨ep,_,cp⟩ := merging_spec le ((xs.take k).mergeSort le) ((xs.drop k).mergeSort le)
    obtain ⟨eq,cq⟩ := cutList_spec k xs
    have total : (xs.take k).length + (xs.drop k).length = xs.length := by simp [k]; omega
    have lim := sort_combine (a:=(xs.take k).length) (b:=(xs.drop k).length)
      (by simp [k]; omega) (by simp [k]; omega)
    rw [total] at lim
    rw [List.length_mergeSort,List.length_mergeSort,total] at cp
    have glue := List.mergeSort_append (le:=le) (xs.take k) (xs.drop k)
      (by simp [k]; omega) (by simp [k]; omega)
    rw [List.take_append_drop] at glue
    rw [stable]
    unfold k at *
    simp only [(scanLen_spec xs).1,(scanLen_spec xs).2,short,ite_false,eq,ea,eb,ep,merge_eq]
    exact ⟨glue.symm,by omega⟩
termination_by xs.length
decreasing_by all_goals simp; omega

/-- Pad *every* step of stable to accommodate a cached comparison. -/
def cachedSort (w : Weight) (xs : IDs) : Run IDs :=
  let a := stable (fun x y => decide (w x ≤ w y)) xs
  ⟨a.val,2000020*a.steps+16⟩

@[simp] theorem cachedSort_val (w : Weight) (xs : IDs) :
    (cachedSort w xs).val = sorted w xs :=
  (stable_spec _ _).1

theorem cachedSort_steps (w : Weight) {xs : IDs} (h : xs.length ≤ 8192) :
    (cachedSort w xs).steps ≤ 10^23 := by
  have lim := Nat.pow_le_pow_left (show xs.length+1 ≤ 8193 by omega) 2
  have cost := (stable_spec (fun x y => decide (w x ≤ w y)) xs).2
  simp only [cachedSort]
  omega

private def meld (x y : Bags) : Run Bags :=
  let r := append x.rejected y.rejected
  let l := append x.live y.live
  let a := append x.accepted y.accepted
  ⟨⟨r.val,l.val,a.val⟩,r.steps+l.steps+a.steps+64⟩

private theorem meld_val (x y : Bags) : (meld x y).val = TwoHeap.merge x y := by
  simp [meld,TwoHeap.merge]

private theorem meld_steps (x y : Bags) (h : (BagIds x).length ≤ 8192) :
    (meld x y).steps ≤ 10^24 := by
  have := append_steps x.rejected y.rejected
  have := append_steps x.live y.live
  have := append_steps x.accepted y.accepted
  simp only [BagIds,List.length_append] at h
  simp only [meld]
  omega

/-- The first split removes k minima. The second keeps the middle and
returns the suffix for acceptance. Neither split traverses more cells
than are present, even when a pop count exceeds the live size. -/
private def pop (w : Weight) (b : Bags) (xs : IDs) (k j : Nat) : Run Bags :=
  let input := append b.live xs
  let z := cachedSort w input.val
  let p := cutList k z.val
  let n := scanLen p.val.2
  let q := cutList (n.val-j) p.val.2
  let r := append b.rejected p.val.1
  let a := append b.accepted q.val.2
  ⟨⟨r.val,q.val.1,a.val⟩,
    input.steps+z.steps+p.steps+n.steps+q.steps+r.steps+a.steps+128⟩

private theorem pop_val (w : Weight) (b : Bags) (xs : IDs) (k j : Nat) :
    (pop w b xs k j).val = TwoHeap.step w b xs k j := by
  simp only [pop,TwoHeap.step,append_val,cachedSort_val,
    fun k ys => (cutList_spec k ys).1,fun ys => (scanLen_spec ys).1]

private theorem pop_steps (w : Weight) (b : Bags) (xs : IDs) (k j : Nat)
    (h : (BagIds b).length + xs.length ≤ 8192) : (pop w b xs k j).steps ≤ 10^24 := by
  simp only [BagIds,List.length_append] at h
  have input := append_steps b.live xs
  have lim : (b.live ++ xs).length ≤ 8192 := by rw [List.length_append]; omega
  have z := cachedSort_steps w lim
  let ys := sorted w (b.live ++ xs)
  have len : ys.length ≤ 8192 := by simpa [ys,sorted] using lim
  obtain ⟨ep,cp⟩ := cutList_spec k ys
  have n := (scanLen_spec (ys.drop k)).2
  obtain ⟨eq,cq⟩ := cutList_spec ((ys.drop k).length-j) (ys.drop k)
  have r := append_steps b.rejected (ys.take k)
  have a := append_steps b.accepted ((ys.drop k).drop ((ys.drop k).length-j))
  simp only [pop,append_val,cachedSort_val,fun k ys => (cutList_spec k ys).1,
    fun ys => (scanLen_spec ys).1]
  unfold ys at *
  have := List.length_drop (i:=k) (l:=sorted w (b.live ++ xs))
  omega

/-- The recursive cost adds a fixed-size frame for dispatch, child calls,
operand access and returning the resulting three pointers. -/
def refEval (w : Weight) : Tree → Run Bags
  | .nil => ⟨⟨[],[],[]⟩,16⟩
  | .join a b =>
    let x := refEval w a
    let y := refEval w b
    let out := meld x.val y.val
    ⟨out.val,x.steps+y.steps+out.steps+64⟩
  | .batch t xs k j =>
    let x := refEval w t
    let out := pop w x.val xs k j
    ⟨out.val,x.steps+out.steps+64⟩

@[simp] theorem refEval_val (w : Weight) (s : Tree) :
    (refEval w s).val = reference w s := by
  induction s <;> simp_all [refEval,reference,meld_val,pop_val]

theorem refEval_steps (w : Weight) {s : Tree} (h : (ids s).length ≤ 8192) :
    (refEval w s).steps ≤ mass s * 10^25 := by
  induction s with
  | nil => simp [refEval,mass]
  | join a b ia ib =>
    simp only [ids,List.length_append] at h
    specialize ia (by omega)
    specialize ib (by omega)
    have lim := meld_steps (refEval w a).val (refEval w b).val (by
      rw [refEval_val,(TwoHeap.partition w a).length_eq]; omega)
    simp only [refEval,mass]
    omega
  | batch t xs k j ih =>
    simp only [ids,List.length_append] at h
    specialize ih (by omega)
    have lim := pop_steps w (refEval w t).val xs k j (by
      rw [refEval_val,(TwoHeap.partition w t).length_eq]; omega)
    simp only [refEval,mass]
    omega

end LinearMatroid.Ram
