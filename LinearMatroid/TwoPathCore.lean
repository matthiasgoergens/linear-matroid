import LinearMatroid.TwoCore

namespace LinearMatroid.Two
open Offline
open TwoEndpoints (Counts)

abbrev Path := List (IDs × Nat × Nat)

def pathEval (f : Test) (u : Path) (x : Counts) : Counts :=
  u.foldl (fun y b => act y b.1.length (b.1.countP f) b.2.1 b.2.2) x

def Summarizes (u : Path) (s : Nat) (w : Weight) (p : Tree) (v : Path) :=
  size p = 0 ∧ cost p + v.length ≤ 6 ∧
  (ids p ++ v.flatMap Prod.fst).Perm (u.flatMap Prod.fst) ∧
  ∀ w', agrees w w' (u.flatMap Prod.fst) → ∀ (t : Nat) (x : Counts),
    x.size = s → x.live ≤ s →
    pathEval (cheap w' t) u x =
      pathEval (cheap w' t) v (plus x (eval (cheap w' t) p))

end LinearMatroid.Two
