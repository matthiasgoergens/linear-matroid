import LinearMatroid.Forest
namespace LinearMatroid.Forest
open Offline Residual

inductive PlanTree where
  | nil
  | join (a b : PlanTree)
  | step (a : PlanTree) (b : Batch)

def orig : PlanTree → Tree
  | .nil => .nil
  | .join a b => .join (orig a) (orig b)
  | .step a b => extend (orig a) (batch b.g.xs b.k)

def samp (l : Bool) : PlanTree → Tree
  | .nil => .nil
  | .join a b => .join (samp l a) (samp l b)
  | .step a b => extend (samp l a) (batch b.g.rs (rounded l b.k))

def marks (a : Test) : PlanTree → IDs
  | .nil => []
  | .join s t => marks a s ++ marks a t
  | .step s b => marks a s ++ b.g.pick a

def valid (l : Bool) (v : Weight) : PlanTree → Prop
  | .nil => True
  | .join s t => valid l v s ∧ valid l v t
  | .step s b => valid l v s ∧ Good l v b.g

def cost : PlanTree → Nat
  | .nil => 0
  | .join a b => cost a + cost b
  | .step s _ => cost s + 1

end LinearMatroid.Forest
