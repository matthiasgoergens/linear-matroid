import LinearMatroid.TwoCore

namespace LinearMatroid.Two
open Offline

def Sorted (K : Worlds) : Tree → Prop
  | .nil => True
  | .join a b => Sorted K a ∧ Sorted K b
  | .batch t xs _ _ => Sorted K t ∧ ∀ w, K w → xs.Pairwise (fun x y => w x ≤ w y)

end LinearMatroid.Two
