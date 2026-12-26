import Std

/-! Submodularity obstruction for iterated five-cycles.
An interval is measured by the gain in dual rank over a fixed context.
See SPAN_GAP.md for the interpretation of the five child intervals. -/
namespace LinearMatroid.CycleBudget

/-- t is the whole rank gain. a,b are gains of the first two of three consecutive blocks,
u,v those of the two adjacent unions and w that of the triple.
The last two child intervals fit outside those adjacent unions. -/
inductive Witness : Nat → Nat → Prop
  | leaf {t} : 1 ≤ t → Witness 0 t
  | node {k t a b u v w x y z} :
      Witness k a → Witness k b →
      Witness k x → Witness k y → Witness k z →
      a + x ≤ w → u + y ≤ t → v + z ≤ t →
      w + b ≤ u + v → Witness (k+1) t

theorem lower {k t} (h : Witness k t) : 5^k ≤ 2^k * t := by
  induction h with
  | leaf e => simpa
  | @node k t a b u v w x y z _ _ _ _ _ ax uy vz sub ha hb hx hy hz =>
    have s := Nat.mul_le_mul_left (2^k) sub
    have i := Nat.mul_le_mul_left (2^k) ax
    have j := Nat.mul_le_mul_left (2^k) uy
    have l := Nat.mul_le_mul_left (2^k) vz
    simp only [Nat.mul_add] at s i j l
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm]
    omega

end LinearMatroid.CycleBudget
