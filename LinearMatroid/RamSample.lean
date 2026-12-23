import LinearMatroid.RamBasic
import LinearMatroid.TwoEightPick

/-! Sampling and marking on a unit-cost RAM. Keep the two live sizes
while constructing the sample. Revisit the original lists to mark them,
so no closures for individual packets or tree nodes are needed. A mask
lookup supplies its own charge. -/
namespace LinearMatroid.Ram
open Offline Two

namespace Sampled

/-- Read at most eight list constructors, branch on the representative,
then write at most eight fresh list cells. The short final group still
pays for up to eight tests. The recursive result is shared. -/
def groups (m : Option (Nat → Run Bool)) : IDs → Run IDs
  | a::b::c::d::e::f::g::y::r =>
    let next := groups m r
    match m with
    | none => ⟨y::next.val,next.steps+160⟩
    | some lookup =>
      let h := lookup y
      ⟨if h.val then a::b::c::d::e::f::g::y::next.val else next.val,
        next.steps+h.steps+160⟩
  | _ => ⟨[],80⟩

def scan (m : Option (Nat → Run Bool)) : IDs → Run IDs
  | [] => ⟨[],8⟩
  | x::xs =>
    let rest := groups m xs
    match m with
    | none => ⟨x::rest.val,rest.steps+40⟩
    | some lookup =>
      let h := lookup x
      ⟨if h.val then x::rest.val else rest.val,rest.steps+h.steps+40⟩

theorem groups_val (m : Option (Nat → Run Bool)) (xs : IDs) :
    (groups m xs).val =
      match m with
      | none => (Eight.tail xs).reps
      | some q => (Eight.tail xs).pick (fun x => (q x).val) := by
  induction xs using Eight.tail.induct with
  | case1 a b c d e f g y r ih =>
    cases m <;> simp only [groups,Eight.tail,ih] <;> rfl
  | case2 xs short =>
    rw [groups, Eight.tail] <;> try assumption
    cases m <;> rfl

theorem scan_none (xs : IDs) : (scan none xs).val = (Eight.packet xs).reps := by
  cases xs <;> simp [scan,groups_val,Eight.packet]

theorem scan_some (m : Nat → Run Bool) (xs : IDs) :
    (scan (some m) xs).val = (Eight.packet xs).pick (fun x => (m x).val) := by
  cases xs <;> simp [scan,groups_val,Eight.packet]

theorem groups_steps (m : Option (Nat → Run Bool)) (xs : IDs) (p : Nat)
    (cap : ∀ q, m = some q → ∀ x, (q x).steps ≤ p) :
    (groups m xs).steps ≤ 160*xs.length + 80 + xs.length*p := by
  induction xs using Eight.tail.induct with
  | case1 a b c d e f g y r ih =>
    cases m with
    | none => simp only [groups,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    | some q =>
      have := cap q rfl y
      simp only [groups,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  | case2 xs short =>
    rw [groups] <;> try assumption
    simp only
    omega

theorem scan_steps (m : Option (Nat → Run Bool)) (xs : IDs) (p : Nat)
    (cap : ∀ q, m = some q → ∀ x, (q x).steps ≤ p) :
    (scan m xs).steps ≤ 160*(xs.length+1) + xs.length*p := by
  cases xs with
  | nil => simp [scan]
  | cons x xs =>
    have h := groups_steps m xs p cap
    cases m with
    | none => simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    | some q =>
      have := cap q rfl x
      simp only [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

private def length : IDs → Run Nat
  | [] => ⟨0,4⟩
  | _::xs =>
    let r := length xs
    ⟨r.val + 1,r.steps + 16⟩

private theorem length_spec (xs : IDs) :
    (length xs).val = xs.length ∧ (length xs).steps ≤ 16*(xs.length+1) := by
  induction xs with
  | nil => simp [length]
  | cons x xs ih => simp only [length,List.length_cons,ih.1,true_and]; omega

structure Sizes where
  tree : Tree
  original : Nat
  sampled : Nat

/-- Live counts allow constant work for the two rounded quotas.
At a batch we allocate a fixed number of tree nodes, use two scans
for lengths, and round by right shifts. -/
def build : Tree → Run Sizes
  | .nil => ⟨⟨.nil,0,0⟩,16⟩
  | .join s t =>
    let a := build s
    let b := build t
    ⟨⟨.join a.val.tree b.val.tree,a.val.original+b.val.original,a.val.sampled+b.val.sampled⟩,
      a.steps+b.steps+64⟩
  | .batch s xs k j =>
    let a := build s
    let r := scan none xs
    let l := length xs
    let u := length r.val
    let n := a.val.original+l.val
    let t := a.val.sampled+u.val
    let d := min k n
    let y := t-d/8-(n-d-j+7)/8
    ⟨⟨.batch (.join a.val.tree (Eight.fresh r.val)) [] (d/8) y,n-k-j,t-d/8-y⟩,
      a.steps+r.steps+l.steps+u.steps+128⟩

theorem build_val (s : Tree) :
    (build s).val = ⟨(Eight.prepare s).1,size s,size (Eight.prepare s).1⟩ := by
  induction s with
  | nil => rfl
  | join a b ia ib =>
    simp only [build,ia,ib,Eight.prepare,Two.size,eval,plus]
  | batch a xs k j ih =>
    simp only [build,ih,scan_none,(length_spec _).1,Eight.prepare,Eight.trimmed,
      Two.size,eval,Eight.eval_fresh,act,plus,List.length_nil,Nat.add_zero]

theorem build_steps (s : Tree) : (build s).steps ≤ 512*mass s := by
  induction s with
  | nil => simp [build,mass]
  | join a b ia ib => simp only [build,mass]; omega
  | batch a xs k j ih =>
    have q := scan_steps none xs 0 (by simp)
    have l := (length_spec xs).2
    have u := (length_spec (Eight.packet xs).reps).2
    have h := (Eight.packet_spec xs).sub.length_le
    simp only [build,mass,scan_none]
    omega

end Sampled

def sample (s : Tree) : Run Tree :=
  let a := Sampled.build s
  ⟨a.val.tree,a.steps+8⟩

@[simp] theorem sample_val (s : Tree) : (sample s).val = (Eight.sampleData s).1 := by
  simp only [sample,Sampled.build_val,Eight.sampleData]

theorem sample_steps (s : Tree) : (sample s).steps ≤ 1000000*(mass s+1)^3 := by
  have := Sampled.build_steps s
  have z : mass s + 1 ≤ (mass s+1)^3 :=
    Nat.le_self_pow (by decide) _
  simp only [sample]
  omega

/-- Each recursive branch performs one metered append. The fixed charge
covers reading the constructor and children, call setup and return. -/
def marksWith : Tree → (Nat → Run Bool) → Run IDs
  | .nil, _ => ⟨[],8⟩
  | .join s t, m =>
    let a := marksWith s m
    let b := marksWith t m
    let z := append a.val b.val
    ⟨z.val,a.steps+b.steps+z.steps+64⟩
  | .batch s xs _ _, m =>
    let a := marksWith s m
    let b := Sampled.scan (some m) xs
    let z := append a.val b.val
    ⟨z.val,a.steps+b.steps+z.steps+64⟩

@[simp] theorem marksWith_val (s : Tree) (m : Nat → Run Bool) :
    (marksWith s m).val = (Eight.sampleData s).2 (fun x => (m x).val) := by
  unfold Eight.sampleData
  induction s <;> simp [marksWith,Sampled.scan_some,Eight.prepare, *]

theorem marksWith_length (s : Tree) (m : Nat → Run Bool) :
    (marksWith s m).val.length ≤ (ids s).length := by
  induction s with
  | nil => simp [marksWith,ids]
  | join a b ia ib =>
    simp only [marksWith,append_val,List.length_append,ids]
    omega
  | batch a xs k j ih =>
    have := ((Eight.packet_spec xs).part (fun x => (m x).val)).length_le
    simp only [marksWith,append_val,List.length_append,ids,Sampled.scan_some]
    omega

private theorem marksWith_cap (s : Tree) (m : Nat → Run Bool) (p M : Nat)
    (cap : ∀ x, (m x).steps ≤ p) (h : mass s ≤ M) :
    (marksWith s m).steps ≤ mass s*(512*(M+1)) + (ids s).length*p := by
  induction s with
  | nil => simp [marksWith,ids,mass]; omega
  | join a b ia ib =>
    rw [mass] at h
    have i := ia (by omega)
    have j := ib (by omega)
    have u := append_steps (marksWith a m).val (marksWith b m).val
    have v := marksWith_length a m
    have w := n_le_mass a
    simp only [marksWith,ids,List.length_append,mass,Nat.add_mul,Nat.one_mul]
    omega
  | batch a xs k j ih =>
    rw [mass] at h
    have i := ih (by omega)
    have u := append_steps (marksWith a m).val (Sampled.scan (some m) xs).val
    have v := marksWith_length a m
    have w := n_le_mass a
    have q := Sampled.scan_steps (some m) xs p (by simpa)
    simp only [marksWith,ids,List.length_append,mass,Nat.add_mul,Nat.one_mul]
    omega

private theorem marks_budget (s : Tree) (m : Nat → Run Bool) (p : Nat)
    (cap : ∀ x, (m x).steps ≤ p) :
    (marksWith s m).steps ≤ 512*(mass s+1)^3 + (ids s).length*p := by
  have a := marksWith_cap s m p (mass s) cap (Nat.le_refl _)
  rw [Nat.mul_left_comm] at a
  have q : mass s * (mass s+1) ≤ (mass s+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have h : (mass s+1)^2 ≤ (mass s+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem marksWith_steps (s : Tree) (m : Nat → Run Bool) (p : Nat)
    (h : ∀ x, (m x).steps ≤ p) :
    (marksWith s m).steps ≤ 1000000*(mass s+1)^3 + (ids s).length*p := by
  have := marks_budget s m p h
  omega

def marks (s : Tree) (m : Test) := marksWith s (fun x => ⟨m x,1⟩)

@[simp] theorem marks_val (s : Tree) (m : Test) :
    (marks s m).val = (Eight.sampleData s).2 m :=
  marksWith_val s (fun x => ⟨m x,1⟩)

theorem marks_steps (s : Tree) (m : Test) :
    (marks s m).steps ≤ 1000000*(mass s+1)^3 := by
  have a := marks_budget s (fun x => ⟨m x,1⟩) 1 (fun _ => Nat.le_refl _)
  have b := n_le_mass s
  have c : mass s + 1 ≤ (mass s+1)^3 := Nat.le_self_pow (by decide) _
  unfold marks
  omega

end LinearMatroid.Ram
