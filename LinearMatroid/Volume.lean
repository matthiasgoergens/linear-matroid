import LinearMatroid.Batches

namespace LinearMatroid.Offline
open Residual

theorem sublists {l : Bool} {v : Weight} {ps : List Batch}
    (good : ∀ b ∈ ps, Good l v b.g) (a : Test) :
    (keys (small l ps)).Sublist (keys (full ps)) ∧
    (picked a ps).Sublist (keys (full ps)) := by
  induction ps with
  | nil => exact ⟨.refl _, .refl _⟩
  | cons b ps ih =>
    rw [List.forall_mem_cons] at good
    obtain ⟨rs, xs⟩ := ih good.2
    simp only [small, full, picked, List.flatMap_cons, keys_append, keys_batch]
    exact ⟨good.1.sub.append rs, (good.1.part a).append xs⟩

/-- The two ranks, after scaling by four, drift apart by at most six
per batch. Rounding arrivals and rounding pops each contribute three.
Truncation at zero cannot increase the discrepancy. -/
theorem rank_spacing {l : Bool} {v : Weight} {ps : List Batch}
    (good : ∀ b ∈ ps, Good l v b.g) (q p d : Nat)
    (u : q ≤ 4*p + d) (z : 4*p ≤ q + d) :
    let x := run (fun _ => true) (full ps) q
    let y := run (fun _ => true) (small l ps) p
    x ≤ 4*y + d + 6*ps.length ∧ 4*y ≤ x + d + 6*ps.length := by
  induction ps generalizing q p d with
  | nil => simp [full, small, run, u, z]
  | cons b ps ih =>
    rw [List.forall_mem_cons] at good
    have hk : b.k ≤ 4*rounded l b.k + 3 ∧ 4*rounded l b.k ≤ b.k+3 := by
      unfold rounded
      split <;> omega
    have := good.1.lo
    have := good.1.hi
    specialize ih good.2 (q+b.g.xs.length-b.k) (p+b.g.rs.length-rounded l b.k)
      (d+6) (by omega) (by omega)
    simp only [small, full, List.flatMap_cons, run_append, run_batch,
      List.countP_true, List.length_cons] at *
    omega

private theorem size_spacing {l : Bool} {v : Weight} {ps : List Batch}
    (good : ∀ b ∈ ps, Good l v b.g) (a : Test) :
    let xs := keys (full ps)
    let rs := keys (small l ps)
    xs.length ≤ 4*rs.length + 3*ps.length ∧
    4*rs.length ≤ xs.length + 3*ps.length ∧
    4*rs.countP (hits l a) ≤ (picked a ps).length + 6*ps.length := by
  induction ps with
  | nil => simp [small,full,picked]
  | cons b ps ih =>
    rw [List.forall_mem_cons] at good
    specialize ih good.2
    have := good.1.lo
    have := good.1.hi
    have := good.1.many a
    simp only [small, full, picked, List.flatMap_cons, keys_append, keys_batch,
      List.length_append, List.length_cons, List.countP_append] at *
    omega

private theorem count_hits (l : Bool) (a : Test) (xs : IDs) :
    if l then xs.countP (hits l a) + xs.countP a = xs.length
    else xs.countP (hits l a) = xs.countP a := by
  cases l <;> induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : a x <;> simp [hits,h] at * <;> omega

/-- The number certified pays both for solving the compressed trace
and for a surplus of at least one sixteenth of the original input. -/
theorem progress {l : Bool} {v : Weight} {ps : List Batch} {a : Test}
    (good : ∀ b ∈ ps, Good l v b.g)
    (few : 96*ps.length ≤ (keys (full ps)).length)
    (orient : if l then 2*run (fun _ => true) (full ps) 0 ≤ (keys (full ps)).length
              else (keys (full ps)).length ≤ 2*run (fun _ => true) (full ps) 0)
    (rank : (keys (small l ps)).countP a = run (fun _ => true) (small l ps) 0) :
    16*(keys (small l ps)).length + (keys (full ps)).length ≤ 16*(picked a ps).length := by
  have := rank_spacing good 0 0 0 (by decide) (by decide)
  have := size_spacing good a
  have h := count_hits l a (keys (small l ps))
  cases l <;> simp only [Bool.false_eq_true, ite_false, ite_true] at orient h <;> omega

end LinearMatroid.Offline
