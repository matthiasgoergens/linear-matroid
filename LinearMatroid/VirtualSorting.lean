import LinearMatroid.OddPerm
import LinearMatroid.Comparison

/-! Even testing whether every threshold loses in the early scan
separates factorially many paths. Thresholds are already ordered. -/
namespace LinearMatroid.VirtualSorting
open Offline Decision OddRank

/-- k keys followed in the labelling by k targets. On input p put
target i after key number i (zero based), except for an optional
single target that goes immediately before that key. -/
def price (k : Nat) (p : IDs) (move : Option Nat) (u : Nat) :=
  if u < k then 3 * p.idxOf u + 1
  else 3 * (u-k) + (if move = some (u-k) then 0 else 2)

def cmp (k : Nat) (p : IDs) (move : Option Nat) : Comparison.Oracle :=
  fun u v => decide (price k p move u ≤ price k p move v)

def Correct (k : Nat) (c : Code) :=
  ∀ p : IDs, p.Perm (List.range k) →
    (Comparison.run (cmp k p none) c).2 0 = true ∧
    ∀ i < k, (Comparison.run (cmp k p (some i)) c).2 0 = false

/-- The block of target i has rank i+1, and one copy per key
immediately after its key. This is its greedy membership test. -/
theorem target (k i : Nat) (p : IDs) (m : Option Nat) (hi : i < k)
    (perm : p.Perm (List.range k)) :
    (p.filter (fun u => decide (price k p m u < price k p m (k+i)))).length < i+1 ↔
      m = some i := by
  have nd := perm.nodup_iff.mpr List.nodup_range
  have len : p.length = k := by simpa using perm.length_eq
  let j := if m = some i then i else i+1
  have eq : p.filter (fun u => decide (price k p m u < price k p m (k+i))) =
      p.take j := by
    conv => lhs; arg 2; rw [← List.take_append_drop j p]
    rw [List.filter_append]
    have a : (p.take j).filter (fun u => decide (price k p m u < price k p m (k+i))) =
        p.take j := by
      apply List.filter_eq_self.mpr
      intro u h
      have hu := List.mem_range.mp (perm.subset (List.mem_of_mem_take h))
      have lt := List.idxOf_lt_length_of_mem h
      have e : p.idxOf u = (p.take j).idxOf u := by
        conv => lhs; arg 2; rw [← List.take_append_drop j p]
        rw [List.idxOf_append, ite_eq_left h]
      rw [List.length_take] at lt
      simp [price,hu,show ¬k+i < k by omega]
      have l : p.idxOf u < j := by omega
      by_cases g : m = some i <;> simp [j,g] at l ⊢ <;> omega
    have b : (p.drop j).filter (fun u => decide (price k p m u < price k p m (k+i))) =
        [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u h
      have hu := List.mem_range.mp (perm.subset (List.mem_of_mem_drop h))
      have no : u ∉ p.take j := by
        have d : (p.take j ++ p.drop j).Nodup := by simpa using nd
        exact fun v => (List.nodup_append.mp d).2.2 u v u h rfl
      have ge : j ≤ p.idxOf u := by
        conv => rhs; arg 2; rw [← List.take_append_drop j p]
        rw [List.idxOf_append,ite_eq_right no,List.length_take,len]
        have : j ≤ k := by unfold j; split <;> omega
        omega
      simp [price,hu,show ¬k+i < k by omega]
      by_cases g : m = some i <;> simp [j,g] at ge ⊢ <;> omega
    rw [a,b,List.append_nil]
  rw [eq,List.length_take,len]
  by_cases g : m = some i <;> simp [j,g] <;> omega

variable {k : Nat}

private def path (k : Nat) (p : IDs) : Code → List Bool
  | .answer _ => []
  | .ask x y l r =>
    if cmp k p none x y then true :: path k p l else false :: path k p r

private def leaves : Code → List (List Bool)
  | .answer _ => [[]]
  | .ask _ _ l r => (leaves l).map (true :: ·) ++ (leaves r).map (false :: ·)

private theorem reached (k : Nat) (p : IDs) (c : Code) : path k p c ∈ leaves c := by
  induction c with
  | answer => simp [path,leaves]
  | ask x y l r il ir =>
    cases h : cmp k p none x y <;> simp [path,leaves,h,il,ir]

private theorem capacity (c : Code) : (leaves c).length ≤ 2 ^ depth c := by
  induction c with
  | answer => exact Nat.le_refl _
  | ask x y l r il ir =>
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left (depth l) (depth r))
    have b := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right (depth l) (depth r))
    simp only [leaves,List.length_append,List.length_map,depth,Nat.add_comm 1,Nat.pow_succ]
    omega

/-- An order agreeing on every comparison shared by p and q follows
the same branch at every node on their common path. -/
private theorem between {p q : IDs} {i : Nat} (c : Code)
    (h : ∀ u v, cmp k p none u v = cmp k q none u v → cmp k p none u v = cmp k p (some i) u v)
    (e : path k p c = path k q c) :
    (Comparison.run (cmp k p none) c).2 = (Comparison.run (cmp k p (some i)) c).2 := by
  induction c with
  | answer => rfl
  | ask u v l t il it =>
    cases hp : cmp k p none u v <;> cases hq : cmp k q none u v <;> simp [path,hp,hq] at e
    · have hr := h u v (hp.trans hq.symm)
      simpa [Comparison.run,←hr,hp] using it e
    · have hr := h u v (hp.trans hq.symm)
      simpa [Comparison.run,←hr,hp] using il e

/-- If x occurs later in q, moving its adjacent target just before x
preserves every comparison shared by p and q. -/
theorem shared {p q : IDs} (hp : p.Perm (List.range k))
    (x : Nat) (hx : x < k) (bad : p.idxOf x < q.idxOf x) :
    ∀ u v, cmp k p none u v = cmp k q none u v →
      cmp k p none u v = cmp k p (some (p.idxOf x)) u v := by
  have nd := hp.nodup_iff.mpr List.nodup_range
  have xm := hp.symm.subset (List.mem_range.mpr hx)
  let i := p.idxOf x
  have unique (u : Nat) (hu : u < k) (e : p.idxOf u = i) : u = x := by
    have m := hp.symm.subset (List.mem_range.mpr hu)
    have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem m)
    unfold i at e
    simp only [e] at a
    exact a.symm.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem xm))
  intro u v eq
  have h := Bool.eq_iff_iff.mp eq
  apply Bool.eq_iff_iff.mpr
  simp only [cmp,decide_eq_true_eq,price,Option.some.injEq,reduceCtorEq,ite_false] at h ⊢
  by_cases a : u < k <;> by_cases b : v < k <;> simp only [a,b,ite_true,ite_false] at h ⊢
  · by_cases e : p.idxOf u = i
    · rw [unique u a e] at h ⊢
      split <;> omega
    split <;> omega
  · by_cases e : p.idxOf v = i
    · rw [unique v b e] at h ⊢
      split <;> omega
    split <;> omega
  · split <;> split <;> omega

private theorem bound {p q : IDs} {c : Code} (ok : Correct k c)
    (hp : p.Perm (List.range k)) (same : path k p c = path k q c)
    (x : Nat) (hx : x < k) : q.idxOf x ≤ p.idxOf x := by
  have xm := hp.symm.subset (List.mem_range.mpr hx)
  have hi := List.idxOf_lt_length_of_mem xm
  rw [hp.length_eq,List.length_range] at hi
  apply Nat.le_of_not_gt
  intro bad
  have keep := shared hp (q := q) x hx bad
  have w := (ok p hp).1
  rw [between c keep same,(ok p hp).2 _ hi] at w
  contradiction

theorem lower {c : Code} (ok : Correct k c) : fact k ≤ 2 ^ depth c := by
  obtain ⟨ps,dp,len,mem⟩ := orders (List.range k) List.nodup_range
  have dis : (ps.map (fun p => path k p c)).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ dp
    intro p q a b ne same
    apply ne
    have hp := mem p a
    have hq := mem q b
    apply List.ext_getElem (hp.length_eq.trans hq.length_eq.symm)
    intro i l r
    have hx := List.mem_range.mp (hp.subset (List.getElem_mem l))
    have eq := Nat.le_antisymm (bound ok hp same p[i] hx) (bound ok hq same.symm p[i] hx)
    rw [(hp.nodup_iff.mpr List.nodup_range).idxOf_getElem i l] at eq
    have z := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hq.symm.subset (List.mem_range.mpr hx)))
    simp only [eq] at z
    exact z.symm
  have sub : ps.map (fun p => path k p c) ⊆ leaves c := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact reached k p c
  simpa [len] using Nat.le_trans (dis.length_le_of_subset sub) (capacity c)

end LinearMatroid.VirtualSorting
