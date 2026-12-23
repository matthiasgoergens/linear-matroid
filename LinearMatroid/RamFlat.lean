import LinearMatroid.RamSolve
import LinearMatroid.RamQuota
import LinearMatroid.RamLists
import LinearMatroid.TwoBasis

/-! The metered front end for interval and upper quotas. Every input
membership test is a one-step oracle. Local charges account for the
empty-list test, saving inputs across calls and building the output.
The upper-quota solver materialises the chosen labels in input order
so the cost includes every lookup made while decoding its mask. -/
namespace LinearMatroid.Ram
open Offline Comparison
open Two.Direct (Work)
open TwoFamily (Rule Attainable Laminar Member buildTree)

/-- Skip the assembly pass for an explicit quota tree. -/
def quotas (s : TwoExchange.Tree) (k : Nat) (le : Oracle) : Run (Work IDs) :=
  let t := Quotas.compile (.quota k k s)
  let a := solve t.val.heap le
  ⟨a.val,t.steps+a.steps+48⟩

@[simp] theorem quotas_val (s : TwoExchange.Tree) (k : Nat) (le : Oracle) :
    (quotas s k le).val = Two.Direct.quotas s k le := by
  simp only [quotas,Quotas.compile_val,solve_val,Two.Direct.quotas,TwoCompile.fixed]

theorem quotas_correct (s : TwoExchange.Tree) (k : Nat)
    (nd : (TwoExchange.labels s).Nodup) (feas : ∃ b, TwoExchange.Basis s k b)
    {le : Oracle} {w : Weight} (r : Represents (TwoExchange.labels s) le w) :
    let a := quotas s k le
    a.steps ≤ 10^45*(TwoFamily.nodes s+1)^4 ∧
    a.val.calls ≤ 35*(TwoExchange.labels s).length ∧ TwoCompile.Optimal s k w a.val.val := by
  refine ⟨?_,by rw [quotas_val]; exact Two.Direct.quotas_correct s k nd feas r⟩
  obtain ⟨b,h⟩ := feas
  have f := solve_steps (TwoFamily.mass_compile_le (.quota k k s)) (by simpa)
    (TwoCompile.closed h) (le:=le) (w:=w) (by rw [TwoCompile.ids_compile]; exact r)
  have t := Nat.le_trans (Quotas.compile_steps (.quota k k s))
    (Nat.mul_le_mul_left _ (TwoFamily.compileWork_le _))
  have lim : 3*TwoFamily.nodes (.quota k k s)+1 ≤ 4*(TwoFamily.nodes s+1) := by
    rw [TwoFamily.nodes]
    omega
  have q := Nat.le_trans f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 4))
  rw [Nat.mul_pow] at q
  have p := Nat.pow_le_pow_right (show 0 < TwoFamily.nodes s+1 by omega) (show 2 ≤ 4 by decide)
  have z : 0 < (TwoFamily.nodes s+1)^4 := Nat.pow_pos (by omega)
  rw [Nat.pow_two] at p
  simp only [quotas,Quotas.compile_val,TwoFamily.nodes,Nat.reducePow] at t q ⊢
  omega

def flat (xs : IDs) (rs : List Rule) (k : Nat) (le : Oracle) : Run (Work IDs) :=
  if xs.isEmpty then ⟨⟨[],0⟩,16⟩ else
    let t := front xs rs k
    let a := solve t.val le
    ⟨a.val,t.steps+a.steps+48⟩

@[simp] theorem flat_val (xs : IDs) (rs : List Rule) (k : Nat) (le : Oracle) :
    (flat xs rs k le).val = Two.Direct.flat xs rs k le := by
  unfold flat Two.Direct.flat
  split <;> simp only [front_val,solve_val,Two.Direct.quotas]

private theorem pos4 (n r : Nat) : 0 < ((n+1)*(r+1))^4 :=
  Nat.pow_pos (Nat.mul_pos (by omega) (by omega))

variable {xs : IDs} {rs : List Rule} {k : Nat} {le : Oracle}

theorem flat_steps (nd : xs.Nodup) (lam : Laminar xs rs)
    (f : Attainable xs rs k) (ord : WeakOrder xs le) :
    (flat xs rs k le).steps ≤ 10^48*((xs.length+1)*(rs.length+1))^4 := by
  have pos := pos4 xs.length rs.length
  unfold flat
  split
  · simp only [Nat.reducePow]; omega
  next ne =>
    have rep := Two.Direct.validTree nd (by simpa using ne) lam f
    obtain ⟨m,h,e⟩ := f
    have feas : TwoExchange.Basis (buildTree xs rs) k (xs.filter m) :=
      ⟨rep.complete m (TwoFamily.root_iff.mpr h),e⟩
    have sub := rep.perm.subset
    have r : Represents (Two.ids (TwoCompile.fixed (buildTree xs rs) k)) le (ranks xs le) := by
      rw [TwoCompile.ids_fixed]
      exact fun x hx y hy => represents ord x (sub hx) y (sub hy)
    have a := solve_steps (TwoFamily.mass_fixed xs rs k nd)
      (by rw [TwoCompile.ids_fixed]; exact rep.perm.nodup_iff.mpr nd)
      (TwoCompile.closed feas) r
    have lim : TwoFamily.massBound xs.length rs.length + 1 ≤ 7*((xs.length+1)*(rs.length+1)) := by
      simp only [TwoFamily.massBound,TwoFamily.treeBound,Nat.add_mul,Nat.mul_add,
        Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    have b := Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 4))
    rw [Nat.mul_pow] at b
    have c := front_steps xs rs k nd
    simp only [front_val,Nat.reducePow] at b ⊢
    omega

theorem flat_correct (nd : xs.Nodup) (lam : Laminar xs rs)
    (f : Attainable xs rs k) (ord : WeakOrder xs le) :
    let a := flat xs rs k le
    a.steps ≤ 10^48*((xs.length+1)*(rs.length+1))^4 ∧
    a.val.calls ≤ 35*xs.length ∧ Member xs rs k a.val.val ∧
    ∀ b, Member xs rs k b → Dominates xs le a.val.val b := by
  refine ⟨flat_steps nd lam f ord,?_⟩
  rw [flat_val]
  exact Two.Direct.flat_oracle nd lam f le ord

/-- For a feasible family, compute the largest feasible size before
issuing any weight queries. The two hierarchy builds are both billed. -/
def maximum (xs : IDs) (rs : List Rule) (le : Oracle) : Run (Work IDs) :=
  let k := largest xs rs
  let a := flat xs rs k.val le
  ⟨a.val,k.steps+a.steps+32⟩

@[simp] theorem maximum_val (xs : IDs) (rs : List Rule) (le : Oracle) :
    (maximum xs rs le).val = Two.Direct.flat xs rs (Two.Direct.largest xs rs) le := by
  simp only [maximum,largest_val,flat_val]

theorem maximum_correct (nd : xs.Nodup) (lam : Laminar xs rs)
    (f : ∃ j, Attainable xs rs j) (ord : WeakOrder xs le) :
    let a := maximum xs rs le
    let k := Two.Direct.largest xs rs
    a.steps ≤ 10^49*((xs.length+1)*(rs.length+1))^4 ∧
    a.val.calls ≤ 35*xs.length ∧ Member xs rs k a.val.val ∧
    (∀ j, Attainable xs rs j → j ≤ k) ∧
    ∀ b, Member xs rs k b → Dominates xs le a.val.val b := by
  obtain ⟨feas,maximal⟩ := Two.Direct.largest_spec nd lam f
  obtain ⟨bound,cost,ok,best⟩ := flat_correct nd lam feas ord
  simp only [maximum,largest_val]
  refine ⟨?_,cost,ok,maximal,best⟩
  have a := largest_steps xs rs nd
  have pos := pos4 xs.length rs.length
  simp only [Nat.reducePow] at bound ⊢
  omega

/-- Reuse each membership oracle and attach a zero lower bound. -/
def intervals : List Family.Rule → Run (List Rule)
  | [] => ⟨[],8⟩
  | r::rs =>
    let t := intervals rs
    ⟨⟨r.mem,0,r.cap⟩::t.val,t.steps+48⟩

@[simp] theorem intervals_val (us : List Family.Rule) :
    (intervals us).val = Two.Direct.intervalsOf us := by
  induction us <;> simp_all [intervals,Two.Direct.intervalsOf]

theorem intervals_steps (us : List Family.Rule) :
    (intervals us).steps ≤ 48*(us.length+1) := by
  induction us <;> simp only [intervals,List.length_nil,List.length_cons] <;> omega

def basis (xs : IDs) (us : List Family.Rule) (le : Oracle) : Run (Work IDs) :=
  let r := intervals us
  let a := maximum xs r.val le
  let b := select (fun x => member x a.val.val) xs
  ⟨⟨b.val,a.val.calls⟩,r.steps+a.steps+b.steps+64⟩

@[simp] theorem basis_val (xs : IDs) (us : List Family.Rule) (le : Oracle) :
    (basis xs us le).val =
      let a := Two.Direct.basis xs us le
      ⟨xs.filter a.val,a.calls⟩ := by
  simp only [basis,intervals_val,maximum_val,select_val,member_val,Two.Direct.basis]

private theorem size4 (n r : Nat) :
    n*(24*(n+1)+40) + 8 + 48*(r+1) + 64 ≤ 256*((n+1)*(r+1))^4 := by
  have a : n+1 ≤ (n+1)*(r+1) := Nat.le_mul_of_pos_right _ (by omega)
  have b : r+1 ≤ (n+1)*(r+1) := Nat.le_mul_of_pos_left _ (by omega)
  have c : 0 < (n+1)*(r+1) := by omega
  have d : (n+1)*(r+1) ≤ ((n+1)*(r+1))^4 := Nat.le_self_pow (by decide) _
  have e : n*(24*(n+1)+40) ≤ ((n+1)*(r+1))*(64*((n+1)*(r+1))) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_left_comm _ 64,←Nat.pow_two] at e
  have := Nat.pow_le_pow_right c (show 2 ≤ 4 by decide)
  omega

theorem basis_steps {us : List Family.Rule} (nd : xs.Nodup)
    (lam : Family.Laminar xs us) (ord : WeakOrder xs le) :
    (basis xs us le).steps ≤ 10^50*((xs.length+1)*(us.length+1))^4 := by
  let rs := Two.Direct.intervalsOf us
  have l : Laminar xs rs := by
    simpa [TwoFamily.Laminar,rs,Two.Direct.intervalsOf,List.map_map,Function.comp_def,
      TwoFamily.Rule.upper] using lam
  have f : ∃ k, Attainable xs rs k := by
    refine ⟨_,(fun _ => false),?_,rfl⟩
    have z : xs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [TwoFamily.Allows,rs,Two.Direct.intervalsOf,TwoFamily.Rule.ok,z]
  obtain ⟨cost,_,m,_,_⟩ := maximum_correct nd l f ord
  have n : (maximum xs rs le).val.val.length ≤ xs.length := by
    rw [m.2.2.2]
    obtain ⟨p,_,e⟩ := (Two.Direct.largest_spec nd l f).1
    exact Nat.le_trans (Nat.le_of_eq e.symm) (List.length_filter_le ..)
  have sel := select_steps (fun x => member x (maximum xs rs le).val.val) xs
    (24*(xs.length+1)) (fun x => Nat.le_trans (member_steps x _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right n 1)))
  have lrs : rs.length = us.length := List.length_map _
  rw [lrs] at cost
  have := intervals_steps us
  have := size4 xs.length us.length
  simp only [basis,intervals_val,Nat.reducePow,rs] at cost sel ⊢
  omega

theorem basis_correct {us : List Family.Rule} (nd : xs.Nodup)
    (lam : Family.Laminar xs us) (ord : WeakOrder xs le) :
    let a := basis xs us le
    a.steps ≤ 10^50*((xs.length+1)*(us.length+1))^4 ∧
    a.val.calls ≤ 35*xs.length ∧ Family.Allows us a.val.val ∧
      ∀ b : Test, Family.Allows us (xs.filter b) →
        (xs.filter b).length ≤ a.val.val.length ∧ Dominates xs le a.val.val (xs.filter b) := by
  refine ⟨basis_steps nd lam ord,?_⟩
  rw [basis_val]
  exact (Two.Direct.basis_polynomial xs us nd lam le ord).2

end LinearMatroid.Ram
