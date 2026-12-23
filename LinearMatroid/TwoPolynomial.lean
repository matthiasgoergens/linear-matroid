import LinearMatroid.TwoBudget
import LinearMatroid.TwoWalkWork
import LinearMatroid.TwoFamilyWork
import LinearMatroid.TwoFlatRun

/-! Combined comparison and structural work bounds for the direct port.
All work functions are cost semantics. Run solve, classify, quotas or flat
to obtain the result without evaluating the accounting expressions. -/
namespace LinearMatroid.Two.Direct
open Offline Comparison TwoHeap
open TwoFamily (Rule Laminar Attainable Member buildTree)

def polynomial (M : Nat) := Meter.total M (18000*(M+1)^3)

def solveWork (s : Tree) (le : Oracle) := (Meter.execute batchWork s le).steps

variable {s : Tree} {le : Oracle} {w : Weight} {M : Nat}

theorem solveWork_le (h : mass s ≤ M) (nd : (ids s).Nodup) (cl : size s = 0)
    (r : Represents (ids s) le w) : solveWork s le ≤ polynomial M := by
  apply Meter.execute_cap _ h nd cl r
  intro t o v m d p i b
  exact Nat.le_trans (batchWork_bound d p i b)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right m 1) _))

theorem solve_polynomial (nd : (ids s).Nodup) (cl : size s = 0)
    (ord : WeakOrder (ids s) le) :
    solveWork s le ≤ polynomial (mass s) ∧
    (solve s le).calls ≤ 50*n s ∧ (solve s le).val.Nodup ∧
    (solve s le).val.Perm
      (reference (Decision.encode (ids s) (ranks (ids s) le)) s).accepted :=
  ⟨solveWork_le (Nat.le_refl _) nd cl (represents ord),
    solve_correct s nd cl (represents ord)⟩

/-- Each of the two masks is used in two output lists. Charge two
full decodings per side, plus the size scans for the two finishes. -/
def classifyWork (s : Tree) (le : Oracle) :=
  2*mass s + 2*solveWork (finish true s) le + 2*solveWork (finish false s) le

theorem classify_polynomial (nd : (ids s).Nodup) (ord : WeakOrder (ids s) le) :
    classifyWork s le ≤ 2*mass s + 4*polynomial (mass s+1) ∧
    (classify s le).calls ≤ 100*n s ∧
    ∀ x ∈ ids s, let spec := reference (Decision.encode (ids s) (ranks (ids s) le)) s
      (x ∈ (classify s le).rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ (classify s le).live ↔ x ∈ spec.live) ∧
      (x ∈ (classify s le).accepted ↔ x ∈ spec.accepted) := by
  refine ⟨?_,oracle_correct s nd le ord⟩
  have side (b : Bool) : solveWork (finish b s) le ≤ polynomial (mass s+1) :=
    solveWork_le (by simp [finish,mass]) (by simpa) (finish_size _ _)
      (w:=ranks (ids s) le) (by rw [finish_ids]; exact represents ord)
  unfold classifyWork
  have := side true
  have := side false
  omega

def quotaWork (t : TwoExchange.Tree) (k : Nat) (o : Oracle) :=
  TwoFamily.compileWork (.quota k k t) + solveWork (TwoCompile.fixed t k) o

theorem quotas_polynomial (t : TwoExchange.Tree) (k : Nat)
    (nd : (TwoExchange.labels t).Nodup) (feas : ∃ b, TwoExchange.Basis t k b)
    (r : Represents (TwoExchange.labels t) le w) :
    quotaWork t k le ≤ (TwoFamily.nodes t+1)*(TwoFamily.nodes t+1) +
        polynomial (3*(TwoFamily.nodes t+1)) ∧
    (quotas t k le).calls ≤ 50*(TwoExchange.labels t).length ∧
    TwoCompile.Optimal t k w (quotas t k le).val := by
  refine ⟨?_,quotas_correct t k nd feas r⟩
  obtain ⟨b,h⟩ := feas
  exact Nat.add_le_add (TwoFamily.compileWork_le (.quota k k t))
    (solveWork_le (TwoFamily.mass_compile_le (.quota k k t)) (by simpa)
      (TwoCompile.closed h) (w:=w) (by simpa using r))

def flatWork (xs : IDs) (rs : List Rule) (k : Nat) (o : Oracle) :=
  TwoFamily.frontWork xs rs k +
    if xs.isEmpty then 0 else solveWork (TwoCompile.fixed (buildTree xs rs) k) o

def flatPolynomial (n r : Nat) :=
  TwoFamily.frontBound n r + polynomial (TwoFamily.massBound n r)

theorem flat_polynomial {xs : IDs} {rs : List Rule} {k : Nat}
    (nd : xs.Nodup) (lam : Laminar xs rs) (f : Attainable xs rs k) (ord : WeakOrder xs le) :
    flatWork xs rs k le ≤ flatPolynomial xs.length rs.length ∧
    (flat xs rs k le).calls ≤ 50*xs.length ∧ Member xs rs k (flat xs rs k le).val ∧
    ∀ b, Member xs rs k b → Dominates xs le (flat xs rs k le).val b := by
  refine ⟨Nat.add_le_add (TwoFamily.frontWork_le xs rs k nd) ?_,flat_oracle nd lam f le ord⟩
  split
  · exact Nat.zero_le _
  next ne =>
    have rep := validTree nd (by simpa using ne) lam f
    obtain ⟨m,h,e⟩ := f
    have feas : TwoExchange.Basis (buildTree xs rs) k (xs.filter m) :=
      ⟨rep.complete m (TwoFamily.root_iff.mpr h),e⟩
    have sub := rep.perm.subset
    refine solveWork_le (TwoFamily.mass_fixed xs rs k nd) ?_ (TwoCompile.closed feas)
      (w:=ranks xs le) ?_
    · rw [TwoCompile.ids_fixed]
      exact rep.perm.nodup_iff.mpr nd
    · rw [TwoCompile.ids_fixed]
      exact fun x hx y hy => represents ord x (sub hx) y (sub hy)

open Meter

/-- Explicit degree certificates for the structural work polynomials. -/
theorem quartic (m : Nat) : polynomial m ≤ 37000*(m+1)^4 := by
  unfold polynomial total budget unitCost entry localCost probes
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem flat_degree (n r : Nat) :
    flatPolynomial n r ≤ 90000000*((n+1)*(r+1))^4 := by
  have front : TwoFamily.frontBound n r ≤ 100*((n+1)*(r+1))^4 := by
    unfold TwoFamily.frontBound TwoFamily.treeBound TwoFamily.scans
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    simp only [← Nat.mul_assoc]
    omega
  have m : TwoFamily.massBound n r + 1 ≤ 7*((n+1)*(r+1)) := by
    simp only [TwoFamily.massBound,TwoFamily.treeBound,Nat.add_mul,Nat.mul_add,
      Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
    omega
  have q := Nat.le_trans (quartic _) (Nat.mul_le_mul_left 37000 (Nat.pow_le_pow_left m 4))
  rw [Nat.mul_pow] at q
  unfold flatPolynomial
  omega

end LinearMatroid.Two.Direct
