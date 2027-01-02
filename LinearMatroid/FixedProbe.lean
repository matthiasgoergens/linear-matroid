import LinearMatroid.DirectedProbe
import LinearMatroid.PosteriorRows

/-! Fixed absolute stakes for signed deadlines and discounted sparse rows. -/
namespace LinearMatroid.FixedProbe

/-- All weights in common integer units. The unit of shrinkage for a
failed probe is u, and a successful boost creates at most 2u.
A causal code may also discard unused mass. -/
inductive Ledger (u start : Nat) : Nat → Nat → Nat → Prop where
  | init : Ledger u start 0 0 start
  | drop {w s f v} : Ledger u start s f w → v ≤ w → Ledger u start s f v
  | fail {w s f v} : Ledger u start s f w → v+u ≤ w → Ledger u start s (f+1) v
  | boost {w s f v} : Ledger u start s f w → v ≤ w+2*u → Ledger u start (s+1) f v

theorem account {u start s f w : Nat} (l : Ledger u start s f w) :
    w + f*u ≤ start + 2*(s*u) := by
  induction l with
  | init => simp
  | drop => omega
  | fail => rw [Nat.succ_mul]; omega
  | @boost w s f v _ _ ih => rw [Nat.succ_mul s]; omega

theorem deadlines {u start s f w b c r m : Nat} (l : Ledger u start s f w)
    (unit : 0 < u) (cap : start = (2*b+1)*u) (done : s ≤ b)
    (witness : start * 2^m ≤ w * 2^(c+r)) :
    s+f ≤ 5*b+1 ∧ m ≤ c+r := by
  have a := account l
  have z := Nat.mul_le_mul_right u done
  have e : 2*start = start + 2*(b*u) + u := by rw [cap,Nat.add_mul,Nat.mul_assoc]; omega
  constructor
  · have : f ≤ 4*b+1 := by
      apply Nat.le_of_mul_le_mul_right _ unit
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    omega
  · have lt : w < 2*start := by omega
    have j := Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos (c+r))
    have cmp := Nat.lt_of_le_of_lt witness j
    rw [Nat.mul_comm 2 start,Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ] at cmp
    have := Nat.lt_of_mul_lt_mul_left cmp
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this)

/-- Active mass A, inclusive median mass H, surviving weight W',
and preceding total W. Losing at least half of H is enough. -/
theorem discount (A H W W' k : Nat) (active : W ≤ k*A) (median : A ≤ 2*H)
    (pay : 2*W'+H ≤ 2*W) :
    W ≤ 4*k*(W-W') := by
  have := Nat.mul_le_mul_left k (show A ≤ 4*(W-W') by omega)
  rw [Nat.mul_assoc, Nat.mul_left_comm]
  omega

inductive Steps (k start : Nat) : Nat → Nat → Prop where
  | init : Steps k start 0 start
  | ask {w v n} : Steps k start n w → v ≤ w → w ≤ 4*k*(w-v) → Steps k start (n+1) v

theorem sparseBound {k start n w c : Nat} (pos : 0 < k) (t : Steps k start n w)
    (record : start ≤ 2^c*w) (live : 0 < w) : n ≤ c*(4*k) := by
  have aux : 2^n * w^(4*k) ≤ start^(4*k) := by
    clear record live
    induction t with
    | init => simp
    | @ask w v n _ sub paid ih =>
      have p := DirectedProbe.failure (w := v) (r := w-v) (K := 4*k) (by omega)
        (by rw [Nat.add_sub_of_le sub]; exact paid)
      rw [Nat.add_sub_of_le sub] at p
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ p) ih
  have h := Nat.le_trans aux (Nat.pow_le_pow_left record (4*k))
  rw [Nat.mul_pow, ← Nat.pow_mul] at h
  have z := Nat.le_of_mul_le_mul_right h (Nat.pow_pos live)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp z

open LocalLoad PosteriorRows
variable {α β : Type}

/-- A simultaneous leaf bill against a common weighted list, for one
arbitrary compatible input. Neither prices nor slack are fixed in advance. -/
theorem radius (rows : List α) (qs : List β) (c : α → Nat) (d k : Nat)
    (flip : α → β → Bool) (loss : β → Nat)
    (small : ∀ i ∈ rows, k * qs.countP (flip i) ≤ qs.length)
    (cover : ∀ q ∈ qs, loss q ≤ d + bill flip rows c q) :
    k * total qs loss ≤ qs.length * (k*d + total rows c) := by
  have a := Nat.mul_le_mul_left k (mono qs loss _ cover)
  rw [offset,Nat.mul_add,Nat.mul_left_comm k qs.length] at a
  rw [Nat.mul_add]
  exact Nat.le_trans a (Nat.add_le_add_left (billing rows qs c flip k small) _)

end LinearMatroid.FixedProbe
