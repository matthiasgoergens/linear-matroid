import LinearMatroid.PrefixForecast
import LinearMatroid.GapCode
import LinearMatroid.ReleaseGap

/-! A self-delimiting description of recursive rank forecasts. Every
internal split is identified just by positions of wrong predictions. -/
namespace LinearMatroid.ForecastCode
open Classical PrefixForecast GapCode
noncomputable section
variable {α : Type}

/-- Report positions counted backwards in the public reveal list. -/
def bad (M : Rank α) (P A : Mask α) : List α → List Nat
  | [] => []
  | x::t =>
    let tail := bad M (put P A x) A t
    if forecast M x t P ↔ A x then tail else t.length :: tail

theorem count (M : Rank α) (P A : Mask α) (xs : List α) :
    (bad M P A xs).length = mistakes M P A xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons x t ih =>
    simp only [bad,mistakes]
    split <;> simp [ih,Nat.add_comm]

theorem range (M : Rank α) (P A : Mask α) (xs : List α) :
    ∀ i ∈ bad M P A xs, i < xs.length := by
  induction xs generalizing P with
  | nil => simp [bad]
  | cons x t ih =>
    specialize ih (put P A x)
    simp only [bad,List.length_cons]
    split <;> grind

theorem same (M : Rank α) (P A B : Mask α) (xs : List α)
    (eq : bad M P A xs = bad M P B xs) :
    (∀ x ∈ xs, A x ↔ B x) ∧ finish P A xs = finish P B xs := by
  induction xs generalizing P with
  | nil => simp [finish]
  | cons x t ih =>
    have a := range M (put P A x) A t t.length
    have b := range M (put P B x) B t t.length
    simp only [bad] at eq
    have hx : A x ↔ B x := by split at eq <;> split at eq <;> grind
    have hp : put P A x = put P B x := by simp [put,hx]
    have tail : bad M (put P B x) A t = bad M (put P B x) B t := by
      rw [hx,hp] at eq
      split at eq <;> simpa using eq
    obtain ⟨u,v⟩ := ih _ tail
    rw [finish,finish,hp]
    exact ⟨by grind,v⟩

def packet (k : Nat) : List Nat → Bits
  | [] => [false]
  | x::t => true :: (bits k x ++ packet k t)

theorem packet_length (k : Nat) (l : List Nat) :
    (packet k l).length = (k+1)*l.length + 1 := by
  induction l <;> simp [packet,bits_len, *,Nat.mul_add] <;> omega

theorem packet_read (k : Nat) (a b : List Nat) (xs ys : Bits)
    (ok : ∀ i ∈ a, i < 2^k) (ok' : ∀ i ∈ b, i < 2^k)
    (eq : packet k a ++ xs = packet k b ++ ys) : a = b ∧ xs = ys := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [packet]
  | cons x t ih =>
    cases b with
    | nil => simp [packet] at eq
    | cons y u =>
      simp only [packet,List.cons_append,List.cons.injEq,List.append_assoc] at eq
      simp only [List.forall_mem_cons] at ok ok'
      obtain ⟨h,r⟩ := bits_read k x y _ _ ok.1 ok'.1 eq.2
      obtain ⟨s,z⟩ := ih u ok.2 ok'.2 r
      exact ⟨by rw [h,s],z⟩

/-- The output is a permutation of the public list when splits have
two nonempty children and all leaves have size one. Unique decoding
does not even require these restrictions. -/
inductive Tree (α : Type) where
  | leaf
  | node (A : Mask α) (l r : Tree α)

def lo (A : Mask α) (xs : List α) := xs.filter (fun x => decide (A x))
def hi (A : Mask α) (xs : List α) := xs.filter (fun x => decide (¬ A x))

def order (xs : List α) : Tree α → List α
  | .leaf => xs
  | .node A l r => order (lo A xs) l ++ order (hi A xs) r

def width (xs : List α) := xs.length.log2 + 1

def encodeTree (M : Rank α) (P : Mask α) (xs : List α) : Tree α → Bits
  | .leaf => [false]
  | .node A l r =>
    true :: (packet (width xs) (bad M P A xs) ++
      encodeTree M P (lo A xs) l ++ encodeTree M (finish P A xs) (hi A xs) r)

theorem fitsPos (M : Rank α) (P A : Mask α) (xs : List α) :
    ∀ i ∈ bad M P A xs, i < 2^(width xs) := by
  intro i hi
  have le := range M P A xs i hi
  have z : xs.length ≠ 0 := by omega
  exact Nat.lt_trans le ((Nat.log2_lt z).mp (Nat.lt_succ_self _))

theorem recover (M : Rank α) (P : Mask α) (xs : List α) (a b : Tree α)
    (s t : Bits) (eq : encodeTree M P xs a ++ s = encodeTree M P xs b ++ t) :
    order xs a = order xs b ∧ s = t := by
  induction a generalizing P xs b s t with
  | leaf => cases b <;> simp_all [encodeTree,order]
  | node A l r il ir =>
    cases b with
    | leaf => simp [encodeTree] at eq
    | node B u v =>
      simp only [encodeTree,List.cons_append,List.cons.injEq,List.append_assoc] at eq
      obtain ⟨e,h⟩ := packet_read _ _ _ _ _ (fitsPos M P A xs) (fitsPos M P B xs) eq.2
      obtain ⟨agree,f⟩ := same M P A B xs e
      have low : lo A xs = lo B xs := by
        apply List.filter_congr
        intro x hx
        simp [agree x hx]
      have high : hi A xs = hi B xs := by
        apply List.filter_congr
        intro x hx
        simp [agree x hx]
      rw [f,low,high] at h
      obtain ⟨left,h'⟩ := il _ _ _ _ _ h
      obtain ⟨right,endEq⟩ := ir _ _ _ _ _ h'
      simp only [order,low,high,left,right,endEq,and_self]

theorem cost (M : Rank α) (P A : Mask α) (xs : List α) (l r : Tree α) :
    (encodeTree M P xs (.node A l r)).length =
      (width xs + 1)*mistakes M P A xs + 2 +
      (encodeTree M P (lo A xs) l).length +
      (encodeTree M (finish P A xs) (hi A xs) r).length := by
  simp only [encodeTree,List.length_cons,List.length_append,packet_length,count]
  omega

end
end LinearMatroid.ForecastCode

namespace LinearMatroid.ForecastCode
open Classical PrefixForecast
noncomputable section
variable {α : Type}

/-- The bill bound with the outside cheap prefix P already contracted.
The two occurrences of its rank in c cancel. -/
theorem local_bound (M : Rank α) (P A : Mask α) (xs : List α) :
    2^xs.length * (mistakes M P A xs + 2 * sizeOfMask A xs)
      + 4 * total M P xs ≤
    2 * (2^xs.length * (2*M.r (finish P A xs) + xs.length)) := by
  have := identity M P A xs
  have := bound M P A xs
  rw [Nat.mul_add, Nat.mul_left_comm (2^xs.length) 2]
  omega

/-- All failed slot probes halve the remaining integer mass, even
though a successful probe need not remove any mass. -/
inductive Search : Nat → Nat → Nat → Prop
  | stop {a b} (drop : b ≤ a) : Search a b 0
  | fail {a b c k} (half : 2*b ≤ a) (next : Search b c k) : Search a c (k+1)

theorem shrink {a b f : Nat} (s : Search a b f) : 2^f*b ≤ a := by
  induction s with
  | stop drop => simpa
  | fail half next ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    omega

/-- Each insertion starts with the preceding successful slot mass. -/
inductive Walk : Nat → Nat → Nat → Nat → Prop
  | done {a} : Walk a a 0 0
  | insert {a b c k n probes} (one : Search a b k)
      (rest : Walk b c n probes) : Walk a c (n+1) (k+1+probes)

theorem pay {a b n probes : Nat} (w : Walk a b n probes) :
    2^probes*b ≤ 2^n*a := by
  induction w with
  | done => exact Nat.le_refl _
  | @insert a b c k n probes one rest ih =>
    rw [Nat.pow_add, Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ih)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_left_comm,
        Nat.mul_assoc (2^n) 2]
    have := shrink one
    rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem comparisons {a b n probes scale len : Nat} (w : Walk a b n probes)
    (start : a ≤ 2^scale) (word : 2^scale ≤ 2^len*b) :
    2*probes ≤ 2*(n+len) := by
  have t := calc
    2^(probes+scale) = 2^probes * 2^scale := Nat.pow_add _ _ _
    _ ≤ 2^probes * (2^len*b) := Nat.mul_le_mul_left _ word
    _ = 2^len * (2^probes*b) := Nat.mul_left_comm _ _ _
    _ ≤ 2^len * (2^n*a) := Nat.mul_le_mul_left _ (pay w)
    _ ≤ 2^len * (2^n*2^scale) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ start)
    _ = 2^(len+(n+scale)) := by rw [Nat.pow_add, Nat.pow_add 2 n]
  have u : probes + scale ≤ len+(n+scale) :=
    Nat.le_of_not_gt fun h => Nat.not_lt_of_ge t (Nat.pow_lt_pow_right (by decide) h)
  omega

end
end LinearMatroid.ForecastCode

namespace LinearMatroid.ForecastCode
open Classical Freeze MaskLayers
noncomputable section
variable {α : Type}

/-- Pointwise, the rank shortfall of a sample on the early side
plus the late sample's nullity in the contraction pays the cut bill.
The exact saving is the submodularity gap. -/
theorem children (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (A R : Mask α) (late : Nat)
    (inc : M.r (meet A R) ≤ M.r A)
    (cap : M.r (join A R) ≤ M.r A + late) :
    (M.r A - M.r (meet A R)) + (M.r A + late - M.r (join A R)) + M.r R =
      M.r A + late + ReleaseGap.gap M A R := by
  have := ReleaseGap.expand M xs full A R
  omega

/-- Integer units, after summing over all samples. A node can charge
its errors to the two directional child losses. -/
theorem bill_children (mist left right gap cost : Nat)
    (identity : cost + gap = left + right)
    (pred : mist ≤ 4 * cost) :
    mist + 4*gap ≤ 4*left + 4*right := by omega

end
end LinearMatroid.ForecastCode

namespace LinearMatroid.ForecastCode

/-- Charge an entire auxiliary refinement tree to the h values at its
frontier. The refinement nodes need no independent small-loss promise. -/
inductive Refinement : Nat → Nat → Nat → Nat → Prop
  | leaf (h depth) : Refinement h depth h 0
  | node {h d a b left right l r mist gap : Nat}
      (saving : h + 2*gap = a + b)
      (bill : mist + 4*gap ≤ 4*(a+b))
      (lo : Refinement a d left l) (hi : Refinement b d right r) :
      Refinement h (d+1) (left+right) (mist+l+r)

theorem frontier {h d mass errors : Nat} (tree : Refinement h d mass errors) :
    h ≤ mass ∧ errors ≤ 4*d*mass := by
  induction tree with
  | leaf => simp
  | @node h d a b left right l r mist gap saving bill lo hi il ir =>
    rw [Nat.mul_add 4, Nat.add_mul, Nat.mul_add (4*d)]
    omega

end LinearMatroid.ForecastCode
