import LinearMatroid.RamWalk
import LinearMatroid.TwoDual

/-! Cache the number of labels and the live size at every node. Each
traversal visits each tree constructor and its local arrival list once.
The fixed charges include the field reads, projection tag tests, arithmetic,
stack operations and allocation of the annotation or dual result. -/
namespace LinearMatroid.Ram
open Offline Two Two.Direct

inductive Ann where
  | nil
  | node (n live : Nat) (left right : Ann)

def Ann.num : Ann → Nat
  | .nil => 0
  | .node n _ _ _ => n

def Ann.live : Ann → Nat
  | .nil => 0
  | .node _ l _ _ => l

def Ann.left : Ann → Ann
  | .nil => .nil
  | .node _ _ a _ => a

def Ann.right : Ann → Ann
  | .nil => .nil
  | .node _ _ _ b => b

/-- Specification only. The executable pass never calls ids or eval. -/
noncomputable def note : Tree → Ann
  | .nil => .nil
  | .join a b => .node (n (.join a b)) (Two.size (.join a b)) (note a) (note b)
  | .batch a xs k j => .node (n (.batch a xs k j)) (Two.size (.batch a xs k j)) (note a) .nil

@[simp] theorem note_num (s : Tree) : (note s).num = n s := by cases s <;> rfl
@[simp] theorem note_live (s : Tree) : (note s).live = Two.size s := by cases s <;> rfl
@[simp] theorem note_join_left (a b : Tree) : (note (.join a b)).left = note a := rfl
@[simp] theorem note_join_right (a b : Tree) : (note (.join a b)).right = note b := rfl
@[simp] theorem note_batch_left (a : Tree) (xs : IDs) (k j : Nat) :
    (note (.batch a xs k j)).left = note a := rfl
@[simp] theorem note_batch_right (a : Tree) (xs : IDs) (k j : Nat) :
    (note (.batch a xs k j)).right = .nil := rfl

def annotate : Tree → Run Ann
  | .nil => ⟨.nil,16⟩
  | .join a b =>
    let x := annotate a
    let y := annotate b
    ⟨.node (x.val.num+y.val.num) (x.val.live+y.val.live) x.val y.val,
      x.steps+y.steps+128⟩
  | .batch a xs k j =>
    let x := annotate a
    let l := scanLen xs
    ⟨.node (x.val.num+l.val) (x.val.live+l.val-k-j) x.val .nil,
      x.steps+l.steps+128⟩

@[simp] theorem annotate_val (s : Tree) : (annotate s).val = note s := by
  induction s with
  | nil => rfl
  | join a b ia ib =>
    simp only [annotate,ia,ib,note_num,note_live,note,join_len]
    rfl
  | batch a xs k j ih =>
    simp only [annotate,ih,(scanLen_spec xs).1,note_num,note_live,note,n,ids,List.length_append]
    rfl

theorem annotate_steps (s : Tree) : (annotate s).steps ≤ 1000*mass s := by
  induction s <;> simp only [annotate,mass,(scanLen_spec _).2] <;> omega

/-- Dualise bottom up, returning the live size to the parent. Saturating
subtraction keeps the procedure valid when there are excess pops. -/
private def reverseSized : Tree → Run (Tree × Nat)
  | .nil => ⟨(.nil,0),24⟩
  | .join a b =>
    let x := reverseSized a
    let y := reverseSized b
    ⟨(.join x.val.1 y.val.1,x.val.2+y.val.2),x.steps+y.steps+128⟩
  | .batch a xs k j =>
    let x := reverseSized a
    let l := scanLen xs
    let u := x.val.2+l.val
    ⟨(.batch x.val.1 xs (min j (u-k)) (min k u),u-k-j),x.steps+l.steps+128⟩

private theorem reverseSized_val (s : Tree) :
    (reverseSized s).val = (dual s,Two.size s) := by
  induction s <;> simp only [reverseSized,dual,(scanLen_spec _).1, *] <;> rfl

private theorem reverseSized_steps (s : Tree) : (reverseSized s).steps ≤ 500*mass s := by
  induction s <;> simp only [reverseSized,mass,(scanLen_spec _).2] <;> omega

def dualFast (s : Tree) : Run Tree :=
  let x := reverseSized s
  ⟨x.val.1,x.steps+16⟩

@[simp] theorem dualFast_val (s : Tree) : (dualFast s).val = dual s := by
  simp only [dualFast,reverseSized_val]

theorem dualFast_steps (s : Tree) : (dualFast s).steps ≤ 1000*mass s := by
  have := mass_pos s
  have := reverseSized_steps s
  simp only [dualFast]
  omega

end LinearMatroid.Ram
