import LinearMatroid.CyclicSplit
import LinearMatroid.SplitCharge

/-! Median recursion with a nullity allowance growing with depth. -/
namespace LinearMatroid.GapHeight
open LaminarScreen
variable {α : Type}

/-- B ∪ H has size b+h and N-rank b+h. Its closure in M has
rank b+h-k. Removing c coloops preserves at least k units of gap. -/
theorem gap (M N : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (S D F : Mask α) (sub : Sub S F) (b h k c : Nat)
    (relaxed : N.r S = b+h) (nullity : M.r F + k = b+h)
    (col : M.r F = M.r D + c) (unit : N.r F ≤ N.r D + c) :
    M.r D + k ≤ N.r D := by
  have := rankMono N xs full sub
  omega

/-- Nullity is supermodular. S intersects the previous core only
inside the independent B. Taking the cyclic core of F preserves
nullity, and F contains S and the previous core. -/
theorem spacing {k old meet union core : Nat}
    (independent : meet = 0) (supermod : k+old ≤ meet+union)
    (enlarge : union ≤ core) : old+k ≤ core := by omega

/-- The two budgets for a call. Work counts active labels at branches
and (depth + 1) times active labels at stopped leaves. -/
inductive Tree (d : Nat) : Nat → Nat → Nat → Nat → Nat → Prop
  | leaf (j n h : Nat) : Tree d j n h 0 ((j+1)*n)
  | node {j n h a b i l u v x y : Nat}
      (large : 2 ≤ n) (left : 2*a ≤ n+1) (right : 2*b ≤ n+1)
      (sizes : a+b ≤ n) (budget : i+l ≤ h)
      (deep : d ≤ j → 1 ≤ h)
      (lo : Tree d (j+1) a i u x) (hi : Tree d (j+1) b l v y) :
      Tree d j n h (n+u+v) (n+x+y)

variable {d j n h w c : Nat}

theorem charge (t : Tree d j n h w c) : c ≤ (j+1)*n + 2*w := by
  induction t with
  | leaf => omega
  | @node j n h a b i l u v x y _ _ _ sizes _ _ _ _ ih jh =>
    have z := Nat.mul_le_mul_left (j+1+1) sizes
    rw [Nat.mul_add, Nat.succ_mul (j+1) n] at z
    omega

theorem deepTree (t : Tree d j n h w c) (depth : d ≤ j) :
    SplitCharge.Calls n h w := by
  induction t with
  | leaf => exact .done _ _
  | node large left right sizes budget deep _ _ ih jh =>
    exact .split large (deep depth) left right sizes budget
      (ih (by omega)) (jh (by omega))

theorem scans (t : Tree d j n h w c) (p b : Nat)
    (cap : n-1 ≤ 2^p*b) :
    w ≤ (d-j+p)*n + 3*b*h := by
  induction t with
  | leaf => omega
  | @node j n h a z i l u v x y large left right sizes budget deep lo hi ih jh =>
    by_cases e : d ≤ j
    · rw [Nat.sub_eq_zero_of_le e, Nat.zero_add]
      exact SplitCharge.cost
        (deepTree (.node large left right sizes budget deep lo hi) e) p b cap
    · have a1 := ih (by omega)
      have a2 := jh (by omega)
      have a3 := Nat.mul_le_mul_left (d-(j+1)+p) sizes
      have a4 := Nat.mul_le_mul_left (3*b) budget
      rw [Nat.mul_add] at a3 a4
      rw [show d-j+p = d-(j+1)+p+1 by omega, Nat.succ_mul]
      omega

theorem total (t : Tree d 0 n h w c) (small : h ≤ n) :
    c ≤ (2*(d+h.log2)+15)*n := by
  let q := 2^(h.log2+1)
  have hq : h < q := Nat.lt_log2_self
  have cap := Nat.lt_mul_div_succ n (b := q) (by omega)
  have u := scans t (h.log2+1) (n/q+1) (by change n-1 ≤ q*(n/q+1); omega)
  have v := Nat.mul_le_mul_left (n/q) (Nat.le_of_lt hq)
  have z := Nat.div_mul_le_self n q
  have a := charge t
  rw [Nat.mul_assoc 3, Nat.succ_mul (n/q), Nat.sub_zero, ← Nat.add_assoc,
    Nat.succ_mul] at u
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end LinearMatroid.GapHeight
