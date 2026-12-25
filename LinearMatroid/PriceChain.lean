import LinearMatroid.HiddenChain
import LinearMatroid.ExchangeCuts

namespace LinearMatroid.PriceChain
open Runnable Runnable.ExchangeCuts

/-- W is an antichain of last witnesses. Each y = mate x selected x,
so any different selected neighbour would be forced strictly earlier. -/
theorem diagonal {r : List Nat → Nat} {C E B W : List Nat} (mate : Nat → Nat)
    (prec : Nat → Nat → Prop)
    (selected : ∀ x ∈ W, Exchange r C E B x (mate x))
    (forced : ∀ x ∈ W, ∀ z ∈ W, z ≠ x → Exchange r C E B z (mate x) → prec z x)
    (anti : ∀ z ∈ W, ∀ x ∈ W, ¬prec z x) :
    ∀ x ∈ W, ∀ z ∈ W, Exchange r C E B z (mate x) ↔ z = x := by
  intro x hx z hz
  constructor
  · intro h
    exact Classical.byContradiction fun ne => anti z hz x hx (forced x hx z hz ne h)
  · rintro rfl
    exact selected z hz

variable {r : List Nat → Nat} {C E B W : List Nat} {mate : Nat → Nat}

/-- In the contraction of B outside W the mates are nonloops
parallel to their respective witnesses. -/
theorem parallel (law : Lawful r) (base : Basis r C E B)
    (diag : ∀ x ∈ W, ∀ z ∈ W, Exchange r C E B z (mate x) ↔ z = x)
    (x : Nat) (hx : x ∈ W) :
    let K := B.filter (fun z => decide (z ∉ W)) ++ C
    r (mate x :: K) = r K + 1 ∧
    r (mate x :: x :: K) = r (mate x :: K) ∧
    r (mate x :: x :: K) = r (x :: K) := by
  let D := B.filter (fun z => decide (z ∉ W))
  let K := D ++ C
  let A := B.filter (· != x) ++ C
  have ex := (diag x hx x hx).mpr rfl
  have stop : r (mate x :: x :: K) ≤ r (x :: K) := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨z,hz,e⟩ := findExchange law base ex.2.1 ex.2.2.1 (x :: D)
      (B.filter (fun z => decide (z ∈ W ∧ z ≠ x)))
      (by have := ex.1; intro i; simp [D]; grind)
      (by intro i; simp [D]; grind) h
    simp at hz
    exact hz.2.2 ((diag x hx z hz.2.1).mp e)
  have sub : K ⊆ A := by intro i; simp [K,D,A]; grind
  have s := law.diminish (mate x) K A sub
  have up : r (mate x :: A) = r (B ++ C) := ex.2.2.2
  have strict : r A < r (B ++ C) := by
    have a := restrictInd law base (· != x)
    have b : (B.filter (· != x)).length < B.length := List.length_filter_lt_length_iff_exists.mpr ⟨x,ex.1,by simp⟩
    unfold A
    rw [a,base.2.2.1]
    omega
  have m := mono law (A := mate x :: K) (B := mate x :: x :: K) (by intro i; simp; grind)
  have := law.step x K
  have := law.step (mate x) K
  have := law.step (mate x) (x :: K)
  change r (mate x :: K) = r K + 1 ∧ _ = r (mate x :: K) ∧ _ = r (x :: K)
  change _ ∧ r (mate x :: x :: K) = _ ∧ r (mate x :: x :: K) = _
  omega

theorem distinct (diag : ∀ x ∈ W, ∀ z ∈ W, Exchange r C E B z (mate x) ↔ z = x)
    (x z : Nat) (hx : x ∈ W) (hz : z ∈ W) (eq : mate x = mate z) : x = z :=
  (diag z hz x hx).mp (eq ▸ (diag x hx x hx).mpr rfl : Exchange r C E B x (mate z))

/-- Exact D_t rank formula. Query any subset of W and its mates.
The count indexes pairs in the order of the original basis. -/
theorem pairs (law : Lawful r) (base : Basis r C E B)
    (diag : ∀ x ∈ W, ∀ z ∈ W, Exchange r C E B z (mate x) ↔ z = x)
    (X : List Nat) (sub : X ⊆ W ++ W.map mate) :
    let K := B.filter (fun z => decide (z ∉ W)) ++ C
    r (X ++ K) = r K + (B.filter fun z => decide (z ∈ W ∧ (z ∈ X ∨ mate z ∈ X))).length := by
  let D := B.filter (fun z => decide (z ∉ W))
  let H := B.filter fun z => decide (z ∈ W ∧ (z ∈ X ∨ mate z ∈ X))
  let K := D ++ C
  have subW : W ⊆ B := fun {x} hx => ((diag x hx x hx).mpr rfl).1
  have one : r (X ++ (H ++ K)) = r (H ++ K) := by
    apply spanAll law
    intro y hy
    have hy' := sub hy
    simp only [List.mem_append,List.mem_map] at hy'
    rcases hy' with h | ⟨x,hx,rfl⟩
    · exact Nat.le_of_eq (law.ext _ _ (by have := subW h; intro i; simp [H]; grind))
    · have p : r (mate x :: x :: K) = r (x :: K) := (parallel law base diag x hx).2.2
      have s := law.diminish (mate x) (x :: K) (H ++ K)
        (by have := subW hx; intro i; simp [H]; grind)
      omega
  have two : r (H ++ (X ++ K)) = r (X ++ K) := by
    apply spanAll law
    intro x hx
    simp [H] at hx
    rcases hx.2.2 with h | h
    · exact Nat.le_of_eq (law.ext _ _ (by intro i; simp; grind))
    · have p : r (mate x :: x :: K) = r (mate x :: K) := (parallel law base diag x hx.2.1).2.1
      have s := law.diminish x (mate x :: K) (X ++ K) (by intro i; simp; grind)
      rw [law.ext (x :: mate x :: K) (mate x :: x :: K) (by intro i; simp; grind)] at s
      omega
  have same : r (X ++ K) = r (H ++ K) := by
    rw [← two,← one]
    exact law.ext _ _ (by intro i; simp; grind)
  have nd : (H ++ D).Nodup := by
    rw [List.nodup_append]
    exact ⟨base.2.1.filter _,base.2.1.filter _,by intro i; simp [H,D]; grind⟩
  let A := B.filter fun z => decide (z ∈ H ++ D)
  have perm : (H ++ D).Perm A := by
    apply (List.perm_ext_iff_of_nodup nd (base.2.1.filter _)).mpr
    intro i
    simp [H,D]; grind
  have eq : r (H ++ K) = r (A ++ C) := by
    unfold K
    rw [← List.append_assoc]
    exact law.ext _ _ (fun i => (perm.append_right C).mem_iff)
  have ind : r (A ++ C) = r C + A.length := restrictInd law base _
  have ik : r K = r C + D.length := restrictInd law base _
  change r (X ++ K) = r K + H.length
  rw [same,eq,ind,← perm.length_eq,List.length_append,ik]
  omega

/-- The insertion slot disagrees with the price slot only if some
anchor separates the two. Express the conclusion for each polarity. -/
theorem separator (A : List Nat) (i p : Nat)
    (diff : (A.filter (· < i)).length ≠ (A.filter (· ≤ p)).length) :
    (i ≤ p → ∃ a ∈ A, i ≤ a ∧ a ≤ p) ∧
    (p < i → ∃ a ∈ A, p < a ∧ a < i) := by
  constructor <;> intro h <;> apply Classical.byContradiction <;> intro no <;>
    apply diff <;> congr 1 <;> apply List.filter_congr <;> intro a ha <;> simp <;> grind

/-- A valid exchange survives as an inequality in every completion.
Indices i,j are counts through the respective prices. A winner is at
or before chain member i and the loser at or after member j+1. -/
theorem certified (w : Nat → Nat) (c : Nat → Nat) (m b y i j : Nat)
    (sorted : ∀ u v, 0 < u → u < v → v ≤ m → w (c u) < w (c v))
    (left : 0 < i ∧ w b ≤ w (c i))
    (right : j < m ∧ w (c (j+1)) ≤ w y)
    (prices : i ≤ j) : w b < w y :=
  Nat.lt_of_le_of_lt left.2 (Nat.lt_of_lt_of_le
    (sorted i (j+1) left.1 (by omega) right.1) right.2)

/-- On a true insertion the rank hypothesis pays one of g possible
positions. Large g implies a new extreme among retained positions in
the block, even for a subsequence chosen in hindsight. -/
theorem extreme (earlier : List Nat) (l u x a start : Nat)
    (large : 2*a ≤ u-l-1)
    (inside : l < x ∧ x < u ∧ start ≤ x ∧ x < start+a)
    (gap : ∀ z ∈ earlier, z ≤ l ∨ u ≤ z) :
    (∀ z ∈ earlier, start ≤ z → z < start+a → x < z) ∨
    (∀ z ∈ earlier, start ≤ z → z < start+a → z < x) := by
  by_cases h : l + a < x
  · left; intro z hz; have := gap z hz; omega
  · right; intro z hz; have := gap z hz; omega

theorem bill (b n h d R k : Nat)
    (ticket : (2^b)^d ≤ 2^n * 2^h * 2^k)
    (rows : b * R ≤ 3*n + h) :
    b * (d + R) ≤ 4*n + 2*h + k := by
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add] at ticket
  have le : b*d ≤ n+h+k :=
    Nat.le_of_not_gt fun z => Nat.not_lt_of_ge ticket (Nat.pow_lt_pow_right (by decide) z)
  rw [Nat.mul_add]; omega

end LinearMatroid.PriceChain
