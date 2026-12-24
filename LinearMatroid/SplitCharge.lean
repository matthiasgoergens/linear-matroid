import Std

/-! Charge failed relaxation calls in a median recursion.
n is active size, h counts available witnesses, w sums failed sizes. -/
namespace LinearMatroid.SplitCharge

inductive Calls : Nat → Nat → Nat → Prop where
  | done (n h) : Calls n h 0
  | split {n h a b i j u v}
      (large : 2 ≤ n) (witness : 1 ≤ h)
      (left : 2*a ≤ n+1) (right : 2*b ≤ n+1)
      (sizes : a+b ≤ n) (disjoint : i+j ≤ h)
      (l : Calls a i u) (r : Calls b j v) : Calls n h (n+u+v)

theorem tailCost {n h w} (tree : Calls n h w) : w ≤ 3*(n-1)*h := by
  induction tree with
  | done => simp
  | @split n h a b i j u v large wit left right sizes disjoint l r ih jh =>
    have p := Nat.mul_le_mul_right i (show 3*(a-1) ≤ 3*(n-1)-n by omega)
    have q := Nat.mul_le_mul_right j (show 3*(b-1) ≤ 3*(n-1)-n by omega)
    have t := Nat.mul_le_mul_left (3*(n-1)-n) disjoint
    rw [Nat.mul_add] at t
    have e : 3*(n-1)*h = (3*(n-1)-n)*h + n*h := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have := Nat.mul_le_mul_left n wit
    omega

/-- Allow k full levels before charging the remaining sizes to witnesses. -/
theorem cost {n h w} (tree : Calls n h w) (k b : Nat) (cap : n-1 ≤ 2^k*b) :
    w ≤ k*n + 3*b*h := by
  induction k generalizing n h w with
  | zero =>
    simp at cap ⊢
    exact Nat.le_trans (tailCost tree) (Nat.mul_le_mul_right h (by omega))
  | succ k ih =>
    cases tree with
    | done => simp
    | @split _ _ a c i j u v large wit left right sizes disjoint l r =>
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at cap
      have p := ih l (by omega)
      have q := ih r (by omega)
      have s := Nat.mul_le_mul_left k sizes
      have t := Nat.mul_le_mul_left (3*b) disjoint
      rw [Nat.mul_add] at s t
      rw [Nat.succ_mul]
      omega

theorem logarithmic {n h w} (tree : Calls n h w) (small : h ≤ n) :
    w ≤ (h.log2 + 7)*n := by
  let d := 2^(h.log2+1)
  have hd : h < d := Nat.lt_log2_self
  have cap := Nat.lt_mul_div_succ n (b := d) (by omega)
  have t := cost tree (h.log2+1) (n/d+1) (by change n-1 ≤ d*(n/d+1); omega)
  have u := Nat.mul_le_mul_left (n/d) (Nat.le_of_lt hd)
  have v := Nat.div_mul_le_self n d
  rw [Nat.mul_assoc, Nat.succ_mul h.log2, Nat.succ_mul (n/d)] at t
  rw [Nat.add_mul]
  omega

end LinearMatroid.SplitCharge
