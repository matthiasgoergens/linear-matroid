import LinearMatroid.LinearSolve
import LinearMatroid.RamQuota

namespace LinearMatroid.Ram.Fast
open Offline Comparison Two Two.Direct TwoHeap

variable {s : Tree} {le : Oracle} {w : Weight}

def collect (xs : IDs) (p : Test) := select (fun x => ⟨p x,64⟩) xs

@[simp] theorem collect_val (xs : IDs) (p : Test) :
    (collect xs p).val = xs.filter p := select_val _ _

theorem collect_steps (xs : IDs) (p : Test) :
    (collect xs p).steps ≤ xs.length*104+8 :=
  select_steps (fun x => ⟨p x,64⟩) xs 64 (fun _ => Nat.le_refl _)

/-- The flag and tie breaker take constant work per oracle call. -/
def solve (s : Tree) (le : Oracle) : Run (Work IDs) :=
  let xs := enumFast s
  let l := scanLen xs.val
  let a := iterate (tie le) l.val s false
  let y := collect xs.val (fun x => !a.val.val x)
  ⟨⟨y.val,a.val.calls⟩,xs.steps+l.steps+a.steps+y.steps+32*a.val.calls+128⟩

def answer (s : Tree) (le : Oracle) := iterate (tie le) (n s) s false

theorem solve_mask (nd : (ids s).Nodup) (cl : Two.size s = 0) (r : Represents (ids s) le w) :
    let out := solve s le
    out.steps ≤ 10^40*mass s ∧ out.val.calls ≤ 35*n s ∧
    out.val.val = (ids s).filter (fun x => !(answer s le).val.val x) ∧
    ∀ x ∈ ids s, (answer s le).val.val x = true ↔ hit (Decision.encode (ids s) w) s x := by
  obtain ⟨⟨calls,h⟩,steps⟩ := iterate_spec (tie le) (n s) s false _ (Nat.le_refl _) nd cl
    (tie_spec r) (Decision.strict _ _)
  have := enumFast_steps s
  have := (scanLen_spec (ids s)).2
  have := n_le_mass s
  have := mass_pos s
  have := collect_steps (ids s) (fun x => !(answer s le).val.val x)
  simp only [solve,enumFast_val,(scanLen_spec _).1,collect_val,answer,n,Nat.reducePow] at *
  exact ⟨by omega,calls,trivial,h⟩

theorem solve_correct (nd : (ids s).Nodup) (cl : Two.size s = 0) (r : Represents (ids s) le w) :
    let out := solve s le
    out.steps ≤ 10^40*mass s ∧ out.val.calls ≤ 35*n s ∧ out.val.val.Nodup ∧
    out.val.val.Perm (TwoHeap.reference (Decision.encode (ids s) w) s).accepted := by
  obtain ⟨a,b,e,h⟩ := solve_mask nd cl r
  refine ⟨a,b,?_⟩
  rw [e]
  exact ⟨nd.filter _,accepted_correct nd cl (Decision.strict _ _) h⟩

def classify (s : Tree) (le : Oracle) : Run Direct.Result :=
  let xs := enumFast s
  let l := scanLen xs.val
  let c := counts s
  let a := iterate (tie le) l.val (.batch s [] c.val.size 0) false
  let b := iterate (tie le) l.val (.batch s [] 0 c.val.size) false
  let r := collect xs.val b.val.val
  let m := collect xs.val (fun i => a.val.val i && !b.val.val i)
  let y := collect xs.val (fun i => !a.val.val i)
  ⟨⟨a.val.calls+b.val.calls,r.val,m.val,y.val⟩,xs.steps+l.steps+c.steps+a.steps+b.steps+
    r.steps+m.steps+y.steps+32*(a.val.calls+b.val.calls)+256⟩

theorem classify_correct (nd : (ids s).Nodup) (r : Represents (ids s) le w) :
    let out := classify s le
    let spec := TwoHeap.reference (Decision.encode (ids s) w) s
    out.steps ≤ 10^40*mass s ∧ out.val.calls ≤ 70*n s ∧
    ∀ x ∈ ids s, (x ∈ out.val.rejected ↔ x ∈ spec.rejected) ∧
      (x ∈ out.val.live ↔ x ∈ spec.live) ∧ (x ∈ out.val.accepted ↔ x ∈ spec.accepted) := by
  let side := fun b => iterate (tie le) (n s) (finish b s) false
  have ok (b : Bool) := iterate_spec (tie le) (n s) (finish b s) false
    (Decision.encode (ids s) w) (by simp [n]) (by simpa) (finish_size _ _)
    (by rw [finish_ids]; exact tie_spec r) (Decision.strict _ _)
  simp only [Right,n,finish_ids] at ok
  obtain ⟨⟨ca,ha⟩,wa⟩ := ok true
  obtain ⟨⟨cb,hb⟩,wb⟩ := ok false
  have ans := classify_from_masks nd (Decision.strict _ _) ha hb
  have := enumFast_steps s
  have := (scanLen_spec (ids s)).2
  have := counts_linear s
  have := n_le_mass s
  have := mass_pos s
  have := collect_steps (ids s) (side false).val.val
  have := collect_steps (ids s) (fun i => (side true).val.val i && !(side false).val.val i)
  have := collect_steps (ids s) (fun i => !(side true).val.val i)
  simp only [classify,enumFast_val,(scanLen_spec _).1,counts_val,collect_val,side,n,
    finish,Two.size,↓reduceIte,Bool.false_eq_true,mass,List.length_nil,Nat.reducePow] at *
  exact ⟨by omega,by omega,ans⟩

def quotas (t : TwoExchange.Tree) (k : Nat) (le : Oracle) : Run (Work IDs) :=
  let a := Quotas.compile (.quota k k t)
  let b := solve a.val.heap le
  ⟨b.val,a.steps+b.steps+64⟩

theorem compile_linear (t : TwoExchange.Tree) :
    (Quotas.compile t).steps ≤ 80*TwoFamily.nodes t := by
  induction t <;> simp only [Quotas.compile,TwoFamily.nodes] <;> omega

theorem quotas_correct {t : TwoExchange.Tree} {k : Nat} (nd : (TwoExchange.labels t).Nodup)
    (feas : ∃ b, TwoExchange.Basis t k b) (r : Represents (TwoExchange.labels t) le w) :
    let out := quotas t k le
    out.steps ≤ 10^41*(TwoFamily.nodes t+1) ∧ out.val.calls ≤ 35*(TwoExchange.labels t).length ∧
    TwoCompile.Optimal t k w out.val.val := by
  obtain ⟨b,hb⟩ := feas
  obtain ⟨a,c,e,h⟩ := solve_mask (s:=TwoCompile.fixed t k) (le:=le) (w:=w)
    (by simpa) (TwoCompile.closed hb) (by simpa)
  have bound : mass (TwoCompile.fixed t k) ≤ 3*(TwoFamily.nodes t+1) :=
    TwoFamily.mass_compile_le (.quota k k t)
  have := compile_linear (.quota k k t)
  simp only [quotas,Quotas.compile_val,show TwoCompile.compile (.quota k k t) = TwoCompile.fixed t k from rfl]
  simp only [n,TwoCompile.ids_fixed] at c e h
  refine ⟨?_,c,?_⟩
  · simp only [TwoFamily.nodes,Nat.reducePow] at *
    omega
  · rw [e]
    exact TwoCompile.optimal nd ⟨b,hb⟩ h

def maximum (t : TwoExchange.Tree) (le : Oracle) : Run (Work IDs) :=
  let a := Quotas.compile t
  let b := quotas t a.val.hi le
  ⟨b.val,a.steps+b.steps+32⟩

theorem maximum_correct {t : TwoExchange.Tree} (nd : (TwoExchange.labels t).Nodup)
    (ok : TwoCompile.viable t = true) (r : Represents (TwoExchange.labels t) le w) :
    let out := maximum t le
    out.steps ≤ 2*10^41*(TwoFamily.nodes t+1) ∧
    out.val.calls ≤ 35*(TwoExchange.labels t).length ∧
    TwoCompile.Optimal t (TwoCompile.upper t) w out.val.val := by
  obtain ⟨a,b,c⟩ := quotas_correct nd ((TwoCompile.feasible_iff ..).mpr
    ⟨ok,TwoCompile.range ok,Nat.le_refl _⟩) r
  have := compile_linear t
  simp only [maximum,Quotas.compile_val,Nat.reducePow] at *
  exact ⟨by omega,b,c⟩

end LinearMatroid.Ram.Fast
