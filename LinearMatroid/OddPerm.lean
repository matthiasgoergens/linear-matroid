import LinearMatroid.Decision

/-! Count distinct strict input orders by inserting each new label
in every possible position. Erasing that label recovers the parent. -/
namespace LinearMatroid.OddRank
open Offline

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

private def positions (x : Nat) : IDs → List IDs
  | [] => [[x]]
  | y::ys => (x::y::ys) :: (positions x ys).map (List.cons y)

private theorem position_spec (x : Nat) (ys : IDs) (fresh : x ∉ ys) :
    (positions x ys).Nodup ∧ (positions x ys).length = ys.length + 1 ∧
    ∀ p ∈ positions x ys, p.Perm (x::ys) ∧ p.erase x = ys := by
  induction ys with
  | nil => simp [positions]
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at fresh
    obtain ⟨ne,absent⟩ := fresh
    obtain ⟨nd,len,all⟩ := ih absent
    rw [positions]
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_,List.Pairwise.map _ (fun a b h e => h (List.cons.inj e).2) nd⟩
      rintro mem
      obtain ⟨_,_,e⟩ := List.mem_map.mp mem
      exact ne (List.cons.inj e).1.symm
    refine ⟨by simp [len],?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|m
    · exact ⟨.refl _,List.erase_cons_head ..⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    obtain ⟨perm,er⟩ := all q hq
    refine ⟨(perm.cons y).trans (.swap x y ys),?_⟩
    rw [List.erase_cons_tail (by simp [Ne.symm ne]),er]

private theorem extend {x : Nat} {xs : IDs} (fresh : x ∉ xs) (ps : List IDs)
    (nd : ps.Nodup) (all : ∀ p ∈ ps, p.Perm xs) :
    (ps.flatMap (positions x)).Nodup ∧
    (ps.flatMap (positions x)).length = (xs.length+1) * ps.length ∧
    ∀ p ∈ ps.flatMap (positions x), p.Perm (x::xs) := by
  induction ps with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨py,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨dy,ly,hy⟩ := position_spec x y (fun h => fresh (py.subset h))
    obtain ⟨dt,lt,ht⟩ := ih tail rest
    rw [List.flatMap_cons]
    constructor
    · refine List.nodup_append.mpr ⟨dy,dt,?_⟩
      rintro a ha b hb rfl
      obtain ⟨z,hz,az⟩ := List.mem_flatMap.mp hb
      have er := ((position_spec x z (fun h => fresh ((rest z hz).subset h))).2.2 a az).2
      exact ne (((hy a ha).2.symm.trans er).symm ▸ hz)
    refine ⟨by rw [List.length_append,ly,lt,py.length_eq,List.length_cons,Nat.mul_succ,Nat.add_comm],?_⟩
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact ((hy p h).1).trans (py.cons x)
    · exact ht p h

theorem orders (xs : IDs) (nd : xs.Nodup) :
    ∃ ps : List IDs, ps.Nodup ∧ ps.length = fact xs.length ∧ ∀ p ∈ ps, p.Perm xs := by
  induction xs with
  | nil => exact ⟨[[]],by simp,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ps,dp,len,hp⟩ := ih tail
    obtain ⟨d,e,h⟩ := extend fresh ps dp hp
    exact ⟨_,d,by rw [e,len,List.length_cons,fact],h⟩

private theorem positive (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [fact]; exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem last_factors (k n : Nat) : k^n ≤ fact (k+n) := by
  induction n with
  | zero => exact positive k
  | succ n ih =>
    rw [Nat.pow_succ,Nat.add_succ,fact,Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem growth (k : Nat) : k^k ≤ fact (2*k) := by
  rw [Nat.two_mul]
  exact last_factors k k

end LinearMatroid.OddRank
