import LinearMatroid.Ports
import LinearMatroid.TableProbes

namespace LinearMatroid.PortTree
open Ports
variable {α β : Type}

/-- A loss of marginal rank at a clone slot kills every later marginal. -/
theorem slots (P : Parent β) (B : Mask β) (g i : Nat) (hi : i ≤ g) :
    P.r B i = min (P.r B 0 + i) (P.r B g) := by
  have up (u v : Nat) (h : u ≤ v) :
      P.r B u ≤ P.r B v ∧ P.r B v ≤ P.r B u + (v-u) := by
    induction v with
    | zero => have := P.slots B 0; simp_all
    | succ v ih =>
      by_cases a : u ≤ v
      · have := ih a; have := P.slots B v; omega
      · rw [show u = v+1 by omega]; simp
  have cap := up 0 i (Nat.zero_le _)
  have grow := up i g hi
  by_cases eq : P.r B i = P.r B 0 + i
  · omega
  have flat : ∃ j, j < i ∧ P.r B (j+1) = P.r B j := by
    clear hi grow cap
    induction i with
    | zero => simp at eq
    | succ i ih =>
      by_cases h : P.r B (i+1) = P.r B i
      · exact ⟨i,by omega,h⟩
      · have := P.slots B i
        obtain ⟨j,a,b⟩ := ih (by omega)
        exact ⟨j,by omega,b⟩
  obtain ⟨j,hj,h⟩ := flat
  have constant (t : Nat) (ht : j ≤ t) : P.r B t = P.r B j := by
    induction t with
    | zero => rw [show j = 0 by omega]
    | succ t ih =>
      by_cases a : j ≤ t
      · have := ih a
        have := P.slotDR B B j t (fun _ => id) a
        have := P.slots B t
        omega
      · rw [show j = t+1 by omega]
  have := constant i (by omega)
  have := constant g (by omega)
  omega

theorem oneBit (P : Parent β) (C : Child α) (A : Mask α) (B : Mask β)
    (g : Nat) (le : gap C A ≤ g) :
    value C P A B = min (C.l.r A + P.r B 0) (C.q.r A + P.r B g) := by
  unfold value
  rw [slots P B g _ le]
  have := C.le A
  unfold gap
  omega

/-- Delaying at most t labels is dominated by the modular bias. -/
theorem bias (a b u v t i j p q : Int) (size : 0 ≤ t)
    (lossA : a-t ≤ u) (lossB : v ≤ b)
    (more : i+1 ≤ j) (probe : q ≤ p) :
    v - t*j + q - b ≤ u - t*i + p - a := by
  have h := Int.mul_le_mul_of_nonneg_left more size
  rw [Int.mul_add,Int.mul_one] at h
  omega

/-- Freeze the preceding minimiser to pay for every copy at once. -/
theorem chunk (before after old newCost zOld zNew fixed : Int)
    (attain : before = fixed + old) (test : after ≤ fixed + newCost)
    (dr : newCost - old ≤ zNew - zOld) : after - before ≤ zNew - zOld := by omega

theorem marks (n r b p a : Nat) (orientation : n ≤ 2*r)
    (rank : 16*r ≤ 16*b+n) (probes : 32*p ≤ n) (pay : b ≤ a+p) :
    13*n ≤ 32*a := by omega

end LinearMatroid.PortTree
