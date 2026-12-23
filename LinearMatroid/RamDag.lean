import LinearMatroid.DagQuota
import LinearMatroid.RamQuota

/-! Charge every cardinality tested in the compatible-split algorithm,
including rebuilding the hierarchy and checking empty supports. The original
rule predicate is a unit operation. Each oriented predicate either reuses
that predicate or adds one complement, with a fixed frame and a captured
pointer. Allow 20 units per unit of the membership-based front end. -/
namespace LinearMatroid.Ram
open Offline
open TwoFamily (Rule)

namespace Dag
open TwoExchange (Tree)

/-- One membership test at the pivot, two subtractions, branch, interval
record, possibly a predicate closure, and cons per rule. -/
def orient (z k : Nat) : List Rule → Run (List Rule)
  | [] => ⟨[],8⟩
  | r::rs =>
    let t := orient z k rs
    ⟨DagQuota.orient z k r :: t.val,t.steps+80⟩

theorem orient_spec (z k : Nat) (rs : List Rule) :
    (orient z k rs).val = rs.map (DagQuota.orient z k) ∧
    (orient z k rs).steps = 8+80*rs.length := by
  induction rs with
  | nil => simp [orient]
  | cons r rs ih =>
    simp only [orient,List.map_cons,List.length_cons,ih.1,ih.2,true_and]
    omega

def emptyRun (xs : IDs) : List Rule → Run Bool
  | [] => ⟨true,8⟩
  | r::rs =>
    let e := Quotas.every (fun i => !r.mem i) xs
    let t := emptyRun xs rs
    ⟨decide (e.val = true → r.lo = 0) && t.val,20*e.steps+t.steps+48⟩

theorem emptyRun_val (xs : IDs) (rs : List Rule) :
    (emptyRun xs rs).val =
      rs.all fun r => decide ((xs.all fun i => !r.mem i) = true → r.lo = 0) := by
  induction rs <;> simp only [emptyRun,Quotas.every_val,List.all_cons,List.all_nil, *]

theorem emptyRun_steps (xs : IDs) (rs : List Rule) :
    (emptyRun xs rs).steps ≤ 8+rs.length*(528*(xs.length+1)) := by
  induction rs with
  | nil => simp [emptyRun]
  | cons r rs ih =>
    have e := Quotas.every_steps (fun i => !r.mem i) xs
    simp only [emptyRun,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

structure Range where
  ok : Bool
  lo : Nat
  hi : Nat

/-- Postorder evaluation, reusing the two endpoints at each quota. -/
def range : Tree → Run Range
  | .leaf _ => ⟨⟨true,0,1⟩,32⟩
  | .join a b =>
    let u := range a
    let v := range b
    ⟨⟨u.val.ok && v.val.ok,u.val.lo+v.val.lo,u.val.hi+v.val.hi⟩,u.steps+v.steps+80⟩
  | .quota l h a =>
    let u := range a
    let low := max l u.val.lo
    let high := min h u.val.hi
    ⟨⟨u.val.ok && decide (low ≤ high),low,high⟩,u.steps+80⟩

@[simp] theorem range_val (s : Tree) :
    (range s).val = ⟨TwoCompile.viable s,TwoCompile.lower s,TwoCompile.upper s⟩ := by
  induction s <;> simp only [range,TwoCompile.viable,TwoCompile.lower,TwoCompile.upper, *]

theorem range_steps (s : Tree) : (range s).steps ≤ 80*TwoFamily.compileWork s := by
  induction s <;> simp only [range,TwoFamily.compileWork] <;> omega

def feasible (xs : IDs) (rs : List Rule) (k : Nat) : Run Bool :=
  let e := emptyRun xs rs
  if xs.isEmpty then ⟨e.val && decide (k=0),e.steps+40⟩ else
    let t := Quotas.prepare xs rs
    let a := range t.val
    ⟨e.val && (a.val.ok && decide (a.val.lo ≤ k ∧ k ≤ a.val.hi)),
      e.steps+20*t.steps+a.steps+96⟩

@[simp] theorem feasible_val (xs : IDs) (rs : List Rule) (k : Nat) :
    (feasible xs rs k).val = TwoFamily.feasible xs rs k := by
  unfold feasible TwoFamily.feasible
  split <;> simp only [emptyRun_val,Quotas.prepare_val,range_val] <;> rfl

theorem scale (n r : Nat) : (n+1)*(r+1) ≤ ((n+1)*(r+1))^4 :=
  Nat.le_self_pow (by decide) _

theorem feasible_steps (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) :
    (feasible xs rs k).steps ≤ 21000000*((xs.length+1)*(rs.length+1))^4 := by
  have b := Quotas.combined xs rs k nd
  rw [TwoFamily.compileWork] at b
  have a := range_steps (TwoFamily.buildTree xs rs)
  have c := emptyRun_steps xs rs
  rw [Nat.mul_left_comm rs.length, Nat.mul_comm rs.length] at c
  have p := scale xs.length rs.length
  conv at p => lhs; rw [Nat.mul_add _ rs.length, Nat.mul_one]
  unfold feasible
  split <;> simp only [Quotas.prepare_val] <;> omega

end Dag

def orientRules (xs : IDs) (rs : List Rule) (k : Nat) : Run (List Rule) :=
  let a := Dag.orient (xs.headD 0) k rs
  ⟨a.val,a.steps+16⟩

@[simp] theorem orientRules_val (xs : IDs) (rs : List Rule) (k : Nat) :
    (orientRules xs rs k).val = DagQuota.rules xs rs k :=
  (Dag.orient_spec (xs.headD 0) k rs).1

theorem orientRules_steps (xs : IDs) (rs : List Rule) (k : Nat) :
    (orientRules xs rs k).steps ≤ 80*(rs.length+1) := by
  simp only [orientRules,(Dag.orient_spec _ _ _).2]
  omega

private def trySize (xs : IDs) (rs : List Rule) (k : Nat) : Run Bool :=
  let r := orientRules xs rs k
  let b := Dag.feasible xs r.val k
  ⟨b.val,r.steps+b.steps+32⟩

private theorem trySize_steps (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) :
    (trySize xs rs k).steps ≤ 22000000*((xs.length+1)*(rs.length+1))^4 := by
  have a := orientRules_steps xs rs k
  have b := Dag.feasible_steps xs (DagQuota.rules xs rs k) k nd
  have c := Dag.scale xs.length rs.length
  have h : rs.length+1 ≤ (xs.length+1)*(rs.length+1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [show (DagQuota.rules xs rs k).length = rs.length from List.length_map _] at b
  simp only [trySize,orientRules_val]
  omega

private def descend (p : Nat → Run Bool) : Nat → Run Nat
  | 0 => ⟨0,8⟩
  | j+1 =>
    let t := p (j+1)
    if t.val then ⟨j+1,t.steps+32⟩ else
      let a := descend p j
      ⟨a.val,t.steps+a.steps+48⟩

private theorem descend_val (p : Nat → Run Bool) (n : Nat) :
    (descend p n).val = DagQuota.search (fun j => (p j).val) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descend,DagQuota.search]
    split <;> simp [*]

private theorem descend_steps (p : Nat → Run Bool) (n B : Nat) (h : ∀ j, (p j).steps ≤ B) :
    (descend p n).steps ≤ 8+n*(B+48) := by
  induction n with
  | zero => simp [descend]
  | succ n ih =>
    have := h (n+1)
    simp only [descend,Nat.succ_mul]
    split <;> simp only <;> omega

/-- This entire search is independent of the priority oracle. -/
def dagRank (xs : IDs) (rs : List Rule) : Run Nat :=
  let n := Quotas.count (fun _ => true) xs
  let a := descend (trySize xs rs) n.val
  ⟨a.val,n.steps+a.steps+32⟩

@[simp] theorem dagRank_val (xs : IDs) (rs : List Rule) :
    (dagRank xs rs).val = DagQuota.rank xs rs := by
  simp [dagRank,descend_val,trySize,DagQuota.rank]

theorem dagRank_steps (xs : IDs) (rs : List Rule) (nd : xs.Nodup) :
    (dagRank xs rs).steps ≤ 23000000*(xs.length+1)*((xs.length+1)*(rs.length+1))^4 := by
  have a := Quotas.count_steps (fun _ => true) xs
  have b := descend_steps (trySize xs rs) xs.length _ (fun j => trySize_steps xs rs j nd)
  have c := Dag.scale xs.length rs.length
  have h : xs.length+1 ≤ (xs.length+1)*(rs.length+1) := Nat.le_mul_of_pos_right _ (by omega)
  simp [dagRank]
  rw [Nat.mul_add, Nat.mul_left_comm xs.length] at b
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  omega

end LinearMatroid.Ram
