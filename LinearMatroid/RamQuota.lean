import LinearMatroid.RamBasic
import LinearMatroid.TwoFamilyWork
import LinearMatroid.TwoFlatRun

/-! Unit-cost front end for quotas. The input presents each membership
test as a one-step oracle. Generated tests are singleton equality or
negation of an input test. Every nonconstant iteration below is recursive,
including the nested contains pass through the current ground list.
All scans are eager, even where a Boolean shortcut would suffice. -/
namespace LinearMatroid.Ram
open Offline
open TwoFamily (Rule)

namespace Quotas
open TwoExchange (Tree)

/-- The list loops read a tag, a label and a tail pointer, perform a
predicate test or comparison, then combine/count/allocate on return. -/
def contains (x : Nat) : IDs → Run Bool
  | [] => ⟨false,8⟩
  | y::ys =>
    let a := contains x ys
    ⟨y == x || a.val,a.steps+24⟩

@[simp] theorem contains_val (x : Nat) (xs : IDs) :
    (contains x xs).val = xs.contains x := by
  induction xs <;> simp [contains, *] <;> grind

theorem contains_steps (x : Nat) (xs : IDs) :
    (contains x xs).steps ≤ 24*(xs.length+1) := by
  induction xs <;> simp only [contains,List.length_cons,List.length_nil] <;> omega

def covers (xs : IDs) (m : Test) : IDs → Run Bool
  | [] => ⟨true,8⟩
  | x::ys =>
    let a := contains x xs
    let b := covers xs m ys
    ⟨(!m x || a.val) && b.val,a.steps+b.steps+32⟩

@[simp] theorem covers_val (xs : IDs) (m : Test) (root : IDs) :
    (covers xs m root).val = root.all (fun z => !m z || xs.contains z) := by
  induction root <;> simp [covers, *]

theorem covers_steps (xs : IDs) (m : Test) (root : IDs) :
    (covers xs m root).steps ≤ 64*(1 + root.length*(1+xs.length)) := by
  induction root with
  | nil => simp [covers]
  | cons x ys ih =>
    have := contains_steps x xs
    simp only [covers,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def every (m : Test) : IDs → Run Bool
  | [] => ⟨true,8⟩
  | x::xs =>
    let a := every m xs
    ⟨m x && a.val,a.steps+24⟩

@[simp] theorem every_val (m : Test) (xs : IDs) : (every m xs).val = xs.all m := by
  induction xs <;> simp [every, *]

theorem every_steps (m : Test) (xs : IDs) : (every m xs).steps ≤ 24*(xs.length+1) := by
  induction xs <;> simp only [every,List.length_cons,List.length_nil] <;> omega

def count (m : Test) : IDs → Run Nat
  | [] => ⟨0,8⟩
  | x::xs =>
    let a := count m xs
    ⟨a.val + if m x then 1 else 0,a.steps+24⟩

@[simp] theorem count_val (m : Test) (xs : IDs) : (count m xs).val = xs.countP m := by
  induction xs <;> simp [count,List.countP_cons, *]

theorem count_steps (m : Test) (xs : IDs) : (count m xs).steps ≤ 24*(xs.length+1) := by
  induction xs <;> simp only [count,List.length_cons,List.length_nil] <;> omega

def retain (m : Test) : IDs → Run IDs
  | [] => ⟨[],8⟩
  | x::xs =>
    let a := retain m xs
    ⟨if m x then x::a.val else a.val,a.steps+32⟩

@[simp] theorem retain_val (m : Test) (xs : IDs) : (retain m xs).val = xs.filter m := by
  induction xs <;> simp [retain,List.filter_cons, *]

theorem retain_steps (m : Test) (xs : IDs) : (retain m xs).steps ≤ 32*(xs.length+1) := by
  induction xs <;> simp only [retain,List.length_cons,List.length_nil] <;> omega

/-- Keep a pointer to the winning rule. The empty tail constructs one
singleton predicate. No membership test recursively invokes cut. -/
def cut (xs : IDs) (x : Nat) : List Rule → Run Rule
  | [] => ⟨⟨fun z => decide (z = x),0,0⟩,32⟩
  | r::rs =>
    let p := cut xs x rs
    let a := every r.mem xs
    let b := count p.val.mem xs
    let c := count r.mem xs
    ⟨if r.mem x && !a.val && decide (b.val < c.val) then r else p.val,
      p.steps+a.steps+b.steps+c.steps+64⟩

@[simp] theorem cut_val (xs : IDs) (x : Nat) (rs : List Rule) :
    (cut xs x rs).val = TwoFamily.cut xs x rs := by
  induction rs <;> simp [cut,TwoFamily.cut, *]

theorem cut_steps (xs : IDs) (x : Nat) (rs : List Rule) :
    (cut xs x rs).steps ≤ 32 + 160*(rs.length*(2+3*xs.length)) := by
  induction rs with
  | nil => simp [cut]
  | cons r rs ih =>
    have a := every_steps r.mem xs
    have b := count_steps (cut xs x rs).val.mem xs
    have c := count_steps r.mem xs
    simp only [cut,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def wrap (root xs : IDs) (s : Tree) : List Rule → Run Tree
  | [] => ⟨s,8⟩
  | r::rs =>
    let t := wrap root xs s rs
    let a := covers xs r.mem root
    let b := every r.mem xs
    ⟨if a.val && b.val then .quota r.lo r.hi t.val else t.val,
      t.steps+a.steps+b.steps+64⟩

@[simp] theorem wrap_val (root xs : IDs) (s : Tree) (rs : List Rule) :
    (wrap root xs s rs).val = TwoFamily.wrap root xs s rs := by
  induction rs <;> simp [wrap,TwoFamily.wrap, *]

theorem wrap_steps (root xs : IDs) (s : Tree) (rs : List Rule) :
    (wrap root xs s rs).steps ≤ 8 + 160*(rs.length*(1+root.length*(1+xs.length)+xs.length)) := by
  induction rs with
  | nil => simp [wrap]
  | cons r rs ih =>
    have a := covers_steps xs r.mem root
    have b := every_steps r.mem xs
    simp only [wrap,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def assemble (root : IDs) (rs : List Rule) : Nat → IDs → Run Tree
  | 0, _ | _+1, [] => ⟨.leaf 0,16⟩
  | _+1, [x] =>
    let a := wrap root [x] (.leaf x) rs
    ⟨a.val,a.steps+48⟩
  | fuel+1, x::y::ys =>
    let xs := x::y::ys
    let p := cut xs x rs
    let l := retain p.val.mem xs
    let r := retain (fun z => !p.val.mem z) xs
    let a := assemble root rs fuel l.val
    let b := assemble root rs fuel r.val
    let t := wrap root xs (.join a.val b.val) rs
    ⟨t.val,p.steps+l.steps+r.steps+a.steps+b.steps+t.steps+128⟩

@[simp] theorem assemble_val (root : IDs) (rs : List Rule) (f : Nat) (xs : IDs) :
    (assemble root rs f xs).val = TwoFamily.assemble root rs f xs := by
  induction f generalizing xs with
  | zero => rfl
  | succ f ih =>
    match xs with
    | [] => rfl
    | [_] | _::_::_ => simp [assemble,TwoFamily.assemble,ih]

theorem assemble_steps (root : IDs) (rs : List Rule) (f : Nat) (xs : IDs) :
    (assemble root rs f xs).steps ≤ 1024*TwoFamily.assemblyWork root rs f xs := by
  induction f generalizing xs with
  | zero => simp [assemble,TwoFamily.assemblyWork]
  | succ f ih =>
    match xs with
    | [] => simp [assemble,TwoFamily.assemblyWork]
    | [x] =>
      have a := wrap_steps root [x] (.leaf x) rs
      simp only [List.length_cons,List.length_nil,Nat.zero_add] at a
      simp only [assemble,TwoFamily.assemblyWork,TwoFamily.scans,Nat.mul_add] at a ⊢
      omega
    | x::y::ys =>
      let xs := x::y::ys
      let m := (TwoFamily.cut xs x rs).mem
      have pa := cut_steps xs x rs
      have la := retain_steps m xs
      have ra := retain_steps (fun z => !m z) xs
      have a := ih (xs.filter m)
      have b := ih (xs.filter (fun z => !m z))
      have t := wrap_steps root xs (.join (TwoFamily.assemble root rs f (xs.filter m))
          (TwoFamily.assemble root rs f (xs.filter (fun z => !m z)))) rs
      simp only [assemble,TwoFamily.assemblyWork,cut_val,retain_val,assemble_val]
      dsimp only [m,xs] at a b t pa la ra
      simp only [TwoFamily.scans,Nat.mul_add] at t pa ⊢
      omega

/-- Compute both endpoints and the compiled tree in a single traversal.
The leaf allocates one singleton, the quota case performs two saturated
subtractions and takes a minimum and a maximum. -/
structure Compiled where
  heap : Two.Tree
  lo : Nat
  hi : Nat

def compile : Tree → Run Compiled
  | .leaf x => ⟨⟨.batch .nil [x] 0 0,0,1⟩,48⟩
  | .join a b =>
    let x := compile a
    let y := compile b
    ⟨⟨.join x.val.heap y.val.heap,x.val.lo+y.val.lo,x.val.hi+y.val.hi⟩,
      x.steps+y.steps+80⟩
  | .quota l u t =>
    let x := compile t
    ⟨⟨.batch x.val.heap [] (x.val.hi-u) (l-x.val.lo),max l x.val.lo,min u x.val.hi⟩,
      x.steps+80⟩

@[simp] theorem compile_val (t : Tree) :
    (compile t).val = ⟨TwoCompile.compile t, TwoCompile.lower t, TwoCompile.upper t⟩ := by
  induction t <;> simp only [compile, TwoCompile.compile, TwoCompile.lower, TwoCompile.upper, *]

theorem compile_steps (t : Tree) :
    (compile t).steps ≤ 80*TwoFamily.compileWork t := by
  induction t <;> simp only [compile, TwoFamily.compileWork] <;> omega

def prepare (xs : IDs) (rs : List Rule) : Run Tree :=
  let n := count (fun _ => true) xs
  let t := assemble xs rs n.val xs
  ⟨t.val,n.steps+t.steps+24⟩

@[simp] theorem prepare_val (xs : IDs) (rs : List Rule) :
    (prepare xs rs).val = TwoFamily.buildTree xs rs := by
  simp [prepare,TwoFamily.buildTree]

theorem prepare_steps (xs : IDs) (rs : List Rule) :
    (prepare xs rs).steps ≤ 1024*(xs.length + TwoFamily.assemblyWork xs rs xs.length xs) + 48 := by
  have h := count_steps (fun _ => true) xs
  have a := assemble_steps xs rs xs.length xs
  simp [prepare]
  omega

private theorem front_degree (n r : Nat) :
    TwoFamily.frontBound n r ≤ 100*((n+1)*(r+1))^4 := by
  unfold TwoFamily.frontBound TwoFamily.treeBound TwoFamily.scans
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem combined (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) :
    (prepare xs rs).steps + 80*TwoFamily.compileWork (.quota k k (TwoFamily.buildTree xs rs)) + 64
      ≤ 1000000*((xs.length+1)*(rs.length+1))^4 := by
  have p := prepare_steps xs rs
  have b := Nat.le_trans (TwoFamily.frontWork_le xs rs k nd) (front_degree _ _)
  unfold TwoFamily.frontWork at b
  have t : 0 < ((xs.length+1)*(rs.length+1))^4 :=
    Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  omega

end Quotas

def front (xs : IDs) (rs : List Rule) (k : Nat) : Run Two.Tree :=
  let t := Quotas.prepare xs rs
  let p := Quotas.compile (.quota k k t.val)
  ⟨p.val.heap,t.steps+p.steps+32⟩

@[simp] theorem front_val (xs : IDs) (rs : List Rule) (k : Nat) :
    (front xs rs k).val = TwoCompile.fixed (TwoFamily.buildTree xs rs) k := by
  simp only [front,Quotas.prepare_val,Quotas.compile_val,TwoCompile.fixed]

theorem front_steps (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) :
    (front xs rs k).steps ≤ 1000000*((xs.length+1)*(rs.length+1))^4 := by
  have h := Quotas.combined xs rs k nd
  have a := Quotas.compile_steps (.quota k k (TwoFamily.buildTree xs rs))
  simp only [front,Quotas.prepare_val]
  omega

def largest (xs : IDs) (rs : List Rule) : Run Nat :=
  if xs.isEmpty then ⟨0,8⟩ else
    let t := Quotas.prepare xs rs
    let p := Quotas.compile t.val
    ⟨p.val.hi,t.steps+p.steps+32⟩

@[simp] theorem largest_val (xs : IDs) (rs : List Rule) :
    (largest xs rs).val = Two.Direct.largest xs rs := by
  unfold largest Two.Direct.largest
  split <;> simp only [Quotas.prepare_val,Quotas.compile_val]

theorem largest_steps (xs : IDs) (rs : List Rule) (nd : xs.Nodup) :
    (largest xs rs).steps ≤ 1000000*((xs.length+1)*(rs.length+1))^4 := by
  have h := Quotas.combined xs rs 0 nd
  have a := Quotas.compile_steps (TwoFamily.buildTree xs rs)
  rw [TwoFamily.compileWork] at h
  unfold largest
  split <;> simp only [Quotas.prepare_val] <;> omega

end LinearMatroid.Ram
