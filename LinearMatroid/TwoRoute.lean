import LinearMatroid.TwoScale

/-! Follow a sampled occurrence from its batch to the batch that rejects
it. Side arrivals may be arbitrary merged subtrees. -/
namespace LinearMatroid.TwoScale
open Sync

theorem meld {a : Nat} {q p r s : Bag} (l : Scale a q p) (h : Scale a r s) :
    Scale a (q ++ r) (p ++ s) := by
  intro t
  rw [low_app,low_app,Nat.mul_add]
  exact Nat.add_le_add (l t) (h t)

theorem split (q : Bag) (K N : Nat) :
    (rejected q K ++ (live q K N ++ accepted q K N)).Perm q := by
  unfold live accepted
  rw [List.take_append_drop]
  unfold rejected rest cut
  simp only [List.take_append_drop]
  exact List.mergeSort_perm _ _

/-- The full and sample input at a batch are q and p. D records all
full minimum deletions along the path up to and including the hit.
The two side bags can include any new arrivals at the parent. -/
inductive Route (a y : Nat) : Bag → Bag → Bag → Prop
  | hit {q p : Bag} (K : Nat) (nd : p.Nodup) (hit : y ∈ rejected p (K/a)) :
      Route a y q p (rejected q K)
  | up {q p r s D : Bag} (K N : Nat) (nd : q.Nodup)
      (keep : y ∈ live p (K/a) (ceil N a))
      (side : Scale a r s)
      (later : Route a y (live q K N ++ r) (live p (K/a) (ceil N a) ++ s) D) :
      Route a y q p (rejected q K ++ D)

theorem certify {a y : Nat} {q p D : Bag} (pos : 0 < a) (h : Scale a q p)
    (route : Route a y q p D) : ∀ x ∈ q, x ≤ y → x ∈ D := by
  induction route with
  | hit K nd hy => exact reject h nd hy
  | @up q p r s D K N nd keep side later ih =>
    intro x hx le
    have m := (split q K N).symm.subset hx
    rw [List.mem_append,List.mem_append] at m
    rcases m with done|stay|bad
    · exact List.mem_append_left _ done
    · exact List.mem_append_right _ (ih (meld (scale pos K N h) side) x
        (List.mem_append_left _ stay) le)
    · exact (Nat.not_lt_of_ge le (protect pos h nd keep x bad)).elim

/-- Comparison bound for an arbitrary recursion tree obeying the
local charge, six-batch accounting and certificate counts. -/
inductive Cost : Nat → Nat → Prop
  | base {n c : Nat} (small : n ≤ 1408) (work : c ≤ 1408*n) : Cost n c
  | step {n d h s r z t c u v : Nat}
      (majority : n ≤ 2*d) (batches : 1408*h ≤ 22*n) (sample : 4*s ≤ n+3*h)
      (pops : d ≤ 4*r + 3*h) (marks : 4*r ≤ z+3*h) (residual : z+t ≤ n)
      (work : c ≤ 1408*n) (first : Cost s u) (second : Cost t v) :
      Cost n (c+u+v)

theorem linear {n c : Nat} (h : Cost n c) : c ≤ 11264*n := by
  induction h with
  | base => omega
  | step majority batches sample pops marks residual work first second ih jh =>
    have := sorted_shrink majority (by omega) sample pops marks residual
    omega

end LinearMatroid.TwoScale
