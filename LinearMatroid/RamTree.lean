import LinearMatroid.RamBasic
import LinearMatroid.TwoBinary
import LinearMatroid.TwoDual
import LinearMatroid.TwoDelete

/-! Each nonempty tree case reserves 100 instructions for tag and field
reads, call frames, allocations and the fixed arithmetic of plus or act.
A list case reserves 20 for counting or 50 for building several cells.
The pruning traversal additionally pays the mask body once per label. -/
namespace LinearMatroid.Ram
open Offline Two

private theorem square_lift {s : Tree} {t : Nat} (h : t ≤ 500*mass s*(mass s+1)) :
    t ≤ 1000*(mass s+1)^2 := by
  rw [Nat.pow_two,←Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

private theorem linear_lift {s : Tree} {t : Nat} (h : t ≤ 200*mass s) :
    t ≤ 1000*(mass s+1)^2 := by
  apply square_lift
  rw [Nat.mul_add,Nat.mul_one]
  omega

def enumIds : Tree → Run IDs
  | .nil => ⟨[],20⟩
  | .join a b =>
    let l := enumIds a
    let r := enumIds b
    let out := append l.val r.val
    ⟨out.val,l.steps+r.steps+out.steps+100⟩
  | .batch a xs _ _ =>
    let l := enumIds a
    let out := append l.val xs
    ⟨out.val,l.steps+out.steps+100⟩

@[simp] theorem enumIds_val (s : Tree) : (enumIds s).val = ids s := by
  induction s <;> simp_all [enumIds,ids]

theorem enumIds_steps (s : Tree) : (enumIds s).steps ≤ 1000*(mass s+1)^2 := by
  apply square_lift
  induction s with
  | nil => simp [enumIds,mass]
  | join a b ia ib =>
    have h := append_steps (enumIds a).val (enumIds b).val
    have : (enumIds a).val.length ≤ mass a := by rw [enumIds_val]; exact n_le_mass a
    simp only [enumIds,mass,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega
  | batch a xs k j ih =>
    have h := append_steps (enumIds a).val xs
    have : (enumIds a).val.length ≤ mass a := by rw [enumIds_val]; exact n_le_mass a
    simp only [enumIds,mass,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega

private def tally : IDs → Run Nat
  | [] => ⟨0,8⟩
  | _::xs =>
    let t := tally xs
    ⟨t.val+1,t.steps+20⟩

private theorem tally_spec (xs : IDs) :
    (tally xs).val = xs.length ∧ (tally xs).steps = 20*xs.length+8 ∧
    xs.countP all = xs.length := by
  induction xs <;> simp_all [List.countP_cons,all,tally] <;> omega

/-- Every arrival satisfies the all-label test, so a single length
scan supplies both arguments to act. -/
def counts : Tree → Run TwoEndpoints.Counts
  | .nil => ⟨⟨0,0,0,0⟩,20⟩
  | .join a b =>
    let l := counts a
    let r := counts b
    ⟨plus l.val r.val,l.steps+r.steps+100⟩
  | .batch a xs k j =>
    let l := counts a
    let t := tally xs
    ⟨act l.val t.val t.val k j,l.steps+t.steps+100⟩

@[simp] theorem counts_val (s : Tree) : (counts s).val = eval all s := by
  induction s with
  | nil => rfl
  | join a b ia ib => simp [counts,eval,ia,ib]
  | batch a xs k j ih => simp only [counts,eval,ih,(tally_spec xs).1,(tally_spec xs).2.2]

theorem counts_linear (s : Tree) : (counts s).steps ≤ 150*mass s := by
  induction s with
  | nil => simp [counts,mass]
  | join a b ia ib => simp only [counts,mass]; omega
  | batch a xs k j ih => simp only [counts,mass,(tally_spec xs).2.1]; omega

theorem counts_steps (s : Tree) : (counts s).steps ≤ 1000*(mass s+1)^2 :=
  linear_lift (by have := counts_linear s; omega)

def reverseTree : Tree → Run Tree
  | .nil => ⟨.nil,20⟩
  | .join a b =>
    let l := reverseTree a
    let r := reverseTree b
    ⟨.join l.val r.val,l.steps+r.steps+100⟩
  | .batch a xs k j =>
    let l := reverseTree a
    let c := counts a
    let t := tally xs
    let n := c.val.size + t.val
    ⟨.batch l.val xs (min j (n-k)) (min k n),l.steps+c.steps+t.steps+100⟩

@[simp] theorem reverseTree_val (s : Tree) : (reverseTree s).val = dual s := by
  induction s with
  | nil => rfl
  | join a b ia ib => simp [reverseTree,dual,ia,ib]
  | batch a xs k j ih => simp [reverseTree,dual,Two.size,ih,(tally_spec xs).1]

theorem reverseTree_steps (s : Tree) : (reverseTree s).steps ≤ 1000*(mass s+1)^2 := by
  apply square_lift
  induction s with
  | nil => simp [reverseTree,mass]
  | join a b ia ib =>
    simp only [reverseTree,mass,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega
  | batch a xs k j ih =>
    have := counts_linear a
    simp only [reverseTree,mass,(tally_spec xs).2.1,Nat.mul_add,Nat.add_mul,
      Nat.mul_one,Nat.mul_assoc] at *
    omega

private def singletonTrees : IDs → Run Tree
  | [] => ⟨.nil,8⟩
  | x::xs =>
    let l := singletonTrees xs
    ⟨.join (.batch .nil [x] 0 0) l.val,l.steps+50⟩

private theorem singletonTrees_spec (xs : IDs) :
    (singletonTrees xs).val = leaves xs ∧ (singletonTrees xs).steps = 50*xs.length+8 := by
  induction xs <;> simp_all [singletonTrees,leaves] <;> omega

def binary : Tree → Run Tree
  | .nil => ⟨.nil,20⟩
  | .join a b =>
    let l := binary a
    let r := binary b
    ⟨.join l.val r.val,l.steps+r.steps+100⟩
  | .batch a xs k j =>
    let l := binary a
    let t := singletonTrees xs
    ⟨.batch (.join l.val t.val) [] k j,l.steps+t.steps+100⟩

@[simp] theorem binary_val (s : Tree) : (binary s).val = binarize s := by
  induction s with
  | nil => rfl
  | join a b ia ib => simp [binary,binarize,ia,ib]
  | batch a xs k j ih => simp [binary,binarize,ih,(singletonTrees_spec xs).1]

theorem binary_linear (s : Tree) : (binary s).steps ≤ 150*mass s := by
  induction s with
  | nil => simp [binary,mass]
  | join a b ia ib => simp only [binary,mass]; omega
  | batch a xs k j ih => simp only [binary,mass,(singletonTrees_spec xs).2]; omega

theorem binary_steps (s : Tree) : (binary s).steps ≤ 1000*(mass s+1)^2 :=
  linear_lift (by have := binary_linear s; omega)

private def eraseList (m : Nat → Run Bool) : IDs → Run (IDs × Nat)
  | [] => ⟨([],0),8⟩
  | x::xs =>
    let t := eraseList m xs
    let b := m x
    let out := if b.val then (t.val.1,t.val.2+1) else (x::t.val.1,t.val.2)
    ⟨out,t.steps+b.steps+50⟩

private theorem eraseList_val (m : Nat → Run Bool) (xs : IDs) :
    (eraseList m xs).val = (xs.filter (fun x => !(m x).val),xs.countP (fun x => (m x).val)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : (m x).val <;> simp [eraseList,ih,e]

private theorem eraseList_steps (m : Nat → Run Bool) (xs : IDs) (p : Nat)
    (h : ∀ x, (m x).steps ≤ p) :
    (eraseList m xs).steps ≤ 50*xs.length+8 + xs.length*p := by
  induction xs with
  | nil => simp [eraseList]
  | cons x xs ih =>
    have := h x
    simp only [eraseList,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def eraseTree (m : Nat → Run Bool) : Tree → Run (Tree × Nat)
  | .nil => ⟨(.nil,0),20⟩
  | .join a b =>
    let l := eraseTree m a
    let r := eraseTree m b
    ⟨(.join l.val.1 r.val.1,l.val.2+r.val.2),l.steps+r.steps+100⟩
  | .batch a xs k j =>
    let l := eraseTree m a
    let t := eraseList m xs
    let d := l.val.2 + t.val.2
    ⟨(.batch l.val.1 t.val.1 (k-d) j,d-k),l.steps+t.steps+100⟩

private theorem eraseTree_val (m : Nat → Run Bool) (s : Tree) :
    (eraseTree m s).val = repair (fun x => (m x).val) s := by
  induction s <;> simp_all [eraseTree,repair,eraseList_val]

private theorem eraseTree_steps (m : Nat → Run Bool) (s : Tree) (p : Nat)
    (h : ∀ x, (m x).steps ≤ p) :
    (eraseTree m s).steps ≤ 150*mass s + (ids s).length*p := by
  induction s with
  | nil => simp [eraseTree,mass,ids]
  | join a b ia ib =>
    simp only [eraseTree,mass,ids,List.length_append,Nat.add_mul]
    omega
  | batch a xs k j ih =>
    have := eraseList_steps m xs p h
    simp only [eraseTree,mass,ids,List.length_append,Nat.add_mul]
    omega

def removeWith (s : Tree) (m : Nat → Run Bool) : Run Tree :=
  let a := eraseTree m s
  ⟨a.val.1,a.steps+20⟩

@[simp] theorem removeWith_val (s : Tree) (m : Nat → Run Bool) :
    (removeWith s m).val = prune s (fun x => (m x).val) := by
  simp only [removeWith,prune,eraseTree_val]

theorem removeWith_linear (s : Tree) (m : Nat → Run Bool) (p : Nat)
    (h : ∀ x, (m x).steps ≤ p) :
    (removeWith s m).steps ≤ 180*mass s + (ids s).length*p := by
  have := eraseTree_steps m s p h
  have := mass_pos s
  simp only [removeWith]; omega

theorem removeWith_steps (s : Tree) (m : Nat → Run Bool) (p : Nat)
    (h : ∀ x, (m x).steps ≤ p) :
    (removeWith s m).steps ≤ 1000*(mass s+1)^2 + 2*(ids s).length*p := by
  have := removeWith_linear s m p h
  have := linear_lift (Nat.le_refl (200*mass s))
  rw [Nat.mul_assoc]
  omega

def remove (s : Tree) (m : Test) : Run Tree :=
  removeWith s (fun x => ⟨m x,1⟩)

@[simp] theorem remove_val (s : Tree) (m : Test) : (remove s m).val = prune s m := by
  simp only [remove,removeWith_val]

theorem remove_steps (s : Tree) (m : Test) : (remove s m).steps ≤ 1000*(mass s+1)^2 := by
  have h := removeWith_linear s (fun x => ⟨m x,1⟩) 1 (fun _ => Nat.le_refl _)
  rw [Nat.mul_one] at h
  have := n_le_mass s
  unfold remove
  exact linear_lift (by omega)

end LinearMatroid.Ram
