import LinearMatroid.TwoFacts

namespace LinearMatroid.Two
open Offline

inductive Binary : Tree → Prop where
  | nil : Binary .nil
  | leaf (x : Nat) : Binary (.batch .nil [x] 0 0)
  | join {s t} : Binary s → Binary t → Binary (.join s t)
  | pop {s} (k j : Nat) : Binary s → Binary (.batch s [] k j)

def leaves : IDs → Tree
  | [] => .nil
  | x::xs => .join (.batch .nil [x] 0 0) (leaves xs)

private theorem leaves_spec (xs : IDs) :
    Binary (leaves xs) ∧ ids (leaves xs) = xs ∧
    ∀ f, eval f (leaves xs) = ⟨xs.length,0,xs.countP f,0⟩ := by
  induction xs with
  | nil => exact ⟨.nil,rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨b,e,g⟩ := ih
    rw [leaves]
    refine ⟨.join (.leaf x) b,by simp [ids,e],fun f => ?_⟩
    rw [eval,g]
    cases z : f x <;> simp [eval,act,plus,z,Nat.add_comm]

def binarize : Tree → Tree
  | .nil => .nil
  | .join a b => .join (binarize a) (binarize b)
  | .batch a xs k j => .batch (.join (binarize a) (leaves xs)) [] k j

theorem binarize_spec (s : Tree) :
    Binary (binarize s) ∧ ids (binarize s) = ids s ∧ ∀ f, eval f (binarize s) = eval f s := by
  induction s with
  | nil => exact ⟨.nil,rfl,fun _ => rfl⟩
  | join a b ia ib =>
    obtain ⟨bs,es,gs⟩ := ia
    obtain ⟨bt,et,gt⟩ := ib
    rw [binarize]
    exact ⟨.join bs bt,by rw [ids,ids,es,et],fun f => by rw [eval,eval,gs,gt]⟩
  | batch a xs k j ih =>
    obtain ⟨bs,es,gs⟩ := ih
    obtain ⟨bt,et,gt⟩ := leaves_spec xs
    rw [binarize]
    refine ⟨.pop k j (.join bs bt),by simp [ids,es,et],fun f => ?_⟩
    rw [eval,eval,gs,gt,eval]
    simp [plus,act]

theorem binary (s : Tree) : ∃ t, Binary t ∧ ids t = ids s ∧ ∀ f, eval f t = eval f s :=
  ⟨_,binarize_spec s⟩

end LinearMatroid.Two
