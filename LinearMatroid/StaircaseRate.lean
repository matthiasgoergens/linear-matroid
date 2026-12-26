import LinearMatroid.ShuffleBarrier

/-! A fixed staircase plus additive d rank error. The local input to a
packet is its selected count and its rank on those selected labels. -/
namespace LinearMatroid.StaircaseRate
open ShuffleBarrier

/-- At a subtree of a quota tree, either no ancestor interferes,
or the entire subtree is spanned. Compare two ranks in each case. -/
theorem split (a b p a' b' top ja jb jp ja' e f : Nat)
    (low : ja + jb = jp ∨ ja' = jp)
    (upperA : a ≤ ja + e) (upperB : b ≤ jb + e)
    (upperSpan : a' ≤ ja' + e) (lower : jp ≤ p + f) (cap : b' ≤ top) :
    min (a+b-p) (a'+b'-top-p) ≤ 2*e+f := by omega

/-- For a prefix cut of the staircase, the first branch even has the
exact count of selected labels on the right. -/
theorem pathSplit (a b p a' b' top ja size jp ja' e f : Nat)
    (low : ja + size = jp ∨ ja' = jp)
    (upperA : a ≤ ja + e) (cnt : b ≤ size)
    (upperSpan : a' ≤ ja' + e) (lower : jp ≤ p + f) (cap : b' ≤ top) :
    min (a+b-p) (a'+b'-top-p) ≤ e+f := by omega

structure Packet (m : Nat) where
  count : Nat
  rank : Nat
  defect : count ≤ rank + m
  cap : rank ≤ m
  fits : rank ≤ count

variable {m : Nat}

def count (l : List (Packet m)) := (l.map Packet.count).sum

def value : List (Packet m) → Nat
  | [] => 0
  | a :: l => min (a.rank + count l) (m + value l)

theorem cap (l : List (Packet m)) : value l ≤ l.length*m := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp only [value,List.length_cons,Nat.succ_mul]; omega

/-- At every packet start the preceding even cut has room for at
most one additional label. The final packet boundary is not needed. -/
theorem lower (l : List (Packet m)) (d s tail : Nat) (md : m ≤ d)
    (cuts : ∀ a b, l = a ++ b → b ≠ [] →
       s ≤ d+1 + a.length*m + count b + tail)
    (last : s ≤ 2*d+1 + l.length*m + tail) :
    s ≤ 2*d+1 + value l + tail := by
  induction l generalizing s with
  | nil => simpa [value] using last
  | cons x l ih =>
    have now := cuts [] (x::l) rfl (by simp)
    simp only [List.length_nil,Nat.zero_mul,count,List.map_cons,List.sum_cons] at now
    rw [List.length_cons,Nat.succ_mul l.length m] at last
    have next := ih (s-m) (by
      intro a b eq ne
      have z := cuts (x::a) b (by simp [eq]) ne
      rw [List.length_cons,Nat.succ_mul] at z
      omega) (by omega)
    have := x.defect
    simp only [value,count]
    omega

theorem sandwichLow (l : List (Packet m)) (d s size tail : Nat) (md : m ≤ d)
    (cuts : ∀ a b, l = a ++ b → b ≠ [] →
       s ≤ d+1 + a.length*m + count b + tail)
    (fits : s ≤ size) (cap : s ≤ l.length*m + (2*d+1)) :
    s ≤ padded (l.length*m) (2*d+1) size (value l) tail := by
  have := lower l d s tail md cuts (by omega)
  unfold padded
  omega

/-- After k=2d+1 leading labels the middle alternates zero and one
rank increments. At either end cardinality and total rank clip the answer. -/
theorem prefixRank (d i old tail total : Nat)
    (loc : i ≤ 2*d+1 ∨
      (old = (i-(2*d+1))/2 ∧ tail = 0) ∨
      (2*d+1 + 2*total ≤ i ∧ old = total)) :
    padded total (2*d+1) i old tail =
      min (total+(2*d+1)) (min i (d+(i+1)/2)) := by
  unfold padded
  omega

theorem sandwichHigh (d i old tail total : Nat)
    (loc : 2*i ≤ 2*d+1 ∨
      (old = (2*i-(2*d+1))/2 ∧ tail = 0) ∨
      (2*d+1 + 2*total ≤ 2*i ∧ old = total)) :
    padded total (2*d+1) (2*i) old tail ≤ i+d := by
  rw [prefixRank d (2*i) old tail total loc]; omega

/-- Sharp cut at the first 2d+2 labels, when the other side is large. -/
theorem sharp (d a b top : Nat) (closeness : a ≤ d+1+d) (other : b ≤ top) :
    a+b-top ≤ 2*d+1 := by omega

/-- Placing complete packets first exposes an independent copy of the
next rank function in the differences of consecutive ranks. -/
theorem expose (a : Packet m) (l : List (Packet m)) (empty : count l = 0) :
    value (a::l) = a.rank := by
  have := a.cap
  rw [value,empty]; omega

theorem skipFull (a : Packet m) (l : List (Packet m)) (full : a.rank = m) :
    value (a::l) = m + value l := by
  have bound (u : List (Packet m)) : value u ≤ count u := by
    cases u with
    | nil => simp [value,count]
    | cons b t =>
      have := b.fits
      simp only [value,count,List.map_cons,List.sum_cons]
      omega
  have := bound l
  rw [value,full]; omega

end LinearMatroid.StaircaseRate
