import LinearMatroid.Decision
import LinearMatroid.TwoEndpoints

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

inductive Tree where
  | nil
  | join (a b : Tree)
  | batch (t : Tree) (xs : IDs) (k j : Nat)

def ids : Tree → IDs
  | .nil => []
  | .join a b => ids a ++ ids b
  | .batch t xs _ _ => ids t ++ xs

def cost : Tree → Nat
  | .nil => 0
  | .join a b => cost a + cost b
  | .batch t _ _ _ => cost t + 1

def plus (x y : Counts) : Counts :=
  ⟨x.size+y.size,x.rejected+y.rejected,x.live+y.live,x.accepted+y.accepted⟩

def act (x : Counts) (n c k j : Nat) : Counts :=
  let m := x.size+n-k-j
  ⟨m,x.rejected+min k (x.live+c),min m (x.live+c-k),x.accepted+(x.live+c-k-m)⟩

def eval (f : Test) : Tree → Counts
  | .nil => ⟨0,0,0,0⟩
  | .join a b => plus (eval f a) (eval f b)
  | .batch t xs k j => act (eval f t) xs.length (xs.countP f) k j

def all : Test := fun _ => true
def size (s : Tree) := (eval all s).size
def rank (s : Tree) := (eval all s).rejected
def hit (w : Weight) (s : Tree) (x : Nat) :=
  (eval (cheap w (w x)) s).rejected < (eval (cheap w (w x+1)) s).rejected
instance (w : Weight) (s : Tree) (x : Nat) : Decidable (hit w s x) := by unfold hit; infer_instance

def Exact (s : Tree) (K : Worlds) :=
  ∃ a : Test, ∀ w, K w → ∀ x ∈ ids s, a x = true ↔ hit w s x

end LinearMatroid.Two
