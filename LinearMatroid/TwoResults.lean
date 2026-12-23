import LinearMatroid.TwoBatch
import LinearMatroid.TwoCompileRange
import LinearMatroid.TwoCompileHeap

/-! Unconditional decision-tree bounds for laminar intervals and the
three output sets of a double-ended destructive meld heap. -/
namespace LinearMatroid
open Offline Decision

theorem Two.solve (s : Two.Tree) (nd : (Two.ids s).Nodup) (cl : Two.size s = 0) :
    Can injective (Two.Exact s) (11264*(Two.ids s).length) :=
  Two.solve_of_batch Two.batching s nd cl

namespace TwoCompile
open TwoExchange

theorem linear (s : Tree) (k : Nat) (nd : (labels s).Nodup) (h : ∃ b, Basis s k b) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ 11264*(labels s).length ∧
      ∀ w, Optimal s k w ((labels s).filter (execute w c)) :=
  of_solver 11264 Two.solve s k nd h

theorem max_size (s : Tree) (nd : (labels s).Nodup) (h : viable s = true) :
    ∃ c, localTo (labels s) c ∧ depth c ≤ 11264*(labels s).length ∧
      ∀ w, Optimal s (upper s) w ((labels s).filter (execute w c)) :=
  linear s _ nd ((feasible_iff ..).mpr ⟨h,range h,Nat.le_refl _⟩)

end TwoCompile

namespace TwoHeap
open Two

theorem linear (s : Tree) (nd : (ids s).Nodup) :
    ∃ l h, localTo (ids s) l ∧ localTo (ids s) h ∧ depth l + depth h ≤ 22528*(ids s).length ∧
      ∀ w, Answers s (encode (ids s) w) (execute w l) (execute w h) :=
  of_solver 11264 Two.solve s nd

end TwoHeap
end LinearMatroid
