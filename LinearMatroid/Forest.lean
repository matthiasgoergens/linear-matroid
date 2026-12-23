import LinearMatroid.Evaluation

namespace LinearMatroid.Forest
open Offline Residual

inductive Tree where
  | nil
  | join (a b : Tree)
  | push (a : Tree) (x : Nat)
  | pop (a : Tree)

def ids : Tree → IDs
  | .nil => []
  | .join a b => ids a ++ ids b
  | .push a x => x :: ids a
  | .pop a => ids a

def eval (f : Test) : Tree → Nat
  | .nil => 0
  | .join a b => eval f a + eval f b
  | .push a x => eval f a + if f x then 1 else 0
  | .pop a => eval f a - 1

def won (v : Weight) (s : Tree) (x : Nat) :=
  eval (cheap v (v x)) s < eval (cheap v (v x+1)) s

def extend (s : Tree) : Word → Tree
  | [] => s
  | none :: u => extend (.pop s) u
  | some x :: u => extend (.push s x) u

theorem eval_extend (f : Test) (s : Tree) (u : Word) :
    eval f (extend s u) = run f u (eval f s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => cases a <;> simp [extend,ih,run,eval]

theorem ids_extend (s : Tree) (u : Word) :
    (ids (extend s u)).Perm (ids s ++ keys u) := by
  induction u generalizing s with
  | nil => simp [extend]
  | cons a u ih =>
    cases a with
    | none => exact ih _
    | some x =>
      apply (ih (.push s x)).trans
      exact List.perm_middle.symm

end LinearMatroid.Forest
