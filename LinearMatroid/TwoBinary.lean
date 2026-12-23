import LinearMatroid.TwoFacts

namespace LinearMatroid.Two
open Offline

inductive Binary : Tree → Prop where
  | nil : Binary .nil
  | leaf (x : Nat) : Binary (.batch .nil [x] 0 0)
  | join {s t} : Binary s → Binary t → Binary (.join s t)
  | pop {s} (k j : Nat) : Binary s → Binary (.batch s [] k j)

private theorem listTree (xs : IDs) :
    ∃ t, Binary t ∧ ids t = xs ∧ ∀ f, eval f t = ⟨xs.length,0,xs.countP f,0⟩ := by
  induction xs with
  | nil => exact ⟨.nil,.nil,rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨t,b,e,g⟩ := ih
    refine ⟨.join (.batch .nil [x] 0 0) t,.join (.leaf x) b,by simp [ids,e],fun f => ?_⟩
    rw [eval,g]
    cases z : f x <;> simp [eval,act,plus,z,Nat.add_comm]

theorem binary (s : Tree) : ∃ t, Binary t ∧ ids t = ids s ∧ ∀ f, eval f t = eval f s := by
  induction s with
  | nil => exact ⟨.nil,.nil,rfl,fun _ => rfl⟩
  | join a b ia ib =>
    obtain ⟨s,bs,es,gs⟩ := ia
    obtain ⟨t,bt,et,gt⟩ := ib
    exact ⟨.join s t,.join bs bt,by rw [ids,ids,es,et],fun f => by rw [eval,eval,gs,gt]⟩
  | batch a xs k j ih =>
    obtain ⟨s,bs,es,gs⟩ := ih
    obtain ⟨t,bt,et,gt⟩ := listTree xs
    refine ⟨.batch (.join s t) [] k j,.pop k j (.join bs bt),by simp [ids,es,et],fun f => ?_⟩
    rw [eval,eval,gs,gt,eval]
    simp [plus,act]

end LinearMatroid.Two
