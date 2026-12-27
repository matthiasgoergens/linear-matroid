import LinearMatroid.VirtualSorting
import LinearMatroid.MeldLower

/-! A direct product of one-bit conditional tests. In the hard family
regions occupy disjoint consecutive intervals, so a nonconstant
comparison always belongs to one row. The tree may interleave them. -/
namespace LinearMatroid.SharedBoundary
open OddRank VirtualSorting
open MeldLower (Rows Valid)

abbrev Oracle := Nat → Comparison.Oracle

def plain (k : Nat) (ps : Rows) : Oracle :=
  fun j => VirtualSorting.cmp k (ps[j]?.getD []) none

def moved (k : Nat) (ps : Rows) (r i : Nat) : Oracle :=
  fun j => VirtualSorting.cmp k (ps[j]?.getD []) (if j = r then some i else none)

inductive Tree where
  | leaf (answer : Bool)
  | ask (j x y : Nat) (left right : Tree)

def depth : Tree → Nat
  | .leaf _ => 0
  | .ask _ _ _ l r => max (depth l) (depth r) + 1

def run (o : Oracle) : Tree → Bool
  | .leaf a => a
  | .ask j x y l r => if o j x y then run o l else run o r

def path (o : Oracle) : Tree → List Bool
  | .leaf _ => []
  | .ask j x y l r =>
    if o j x y then true :: path o l else false :: path o r

def Correct (k b : Nat) (c : Tree) :=
  ∀ ps, Valid k b ps → run (plain k ps) c = true ∧
    ∀ r < b, ∀ i < k, run (moved k ps r i) c = false

theorem between {p q w : Oracle} (c : Tree)
    (agree : ∀ j x y, p j x y = q j x y → p j x y = w j x y)
    (same : path p c = path q c) : run p c = run w c := by
  induction c with
  | leaf => rfl
  | ask j x y l r a b =>
    cases hp : p j x y <;> cases hq : q j x y <;> simp [path,hp,hq] at same
    · simp [run,← agree j x y (hp.trans hq.symm),hp,b same]
    · simp [run,← agree j x y (hp.trans hq.symm),hp,a same]

variable {k b : Nat} {ps qs : Rows} {c : Tree}

theorem earlier (ok : Correct k b c) (hp : Valid k b ps)
    (same : path (plain k ps) c = path (plain k qs) c)
    (r : Nat) (hr : r < b) {p q : List Nat}
    (a : ps[r]? = some p) (d : qs[r]? = some q)
    (x : Nat) (hx : x < k) : q.idxOf x ≤ p.idxOf x := by
  have perm := hp.2 p (List.mem_of_getElem? a)
  have hi := List.idxOf_lt_length_of_mem (perm.symm.subset (List.mem_range.mpr hx))
  rw [perm.length_eq,List.length_range] at hi
  apply Nat.le_of_not_gt
  intro bad
  have keep : ∀ j u v, plain k ps j u v = plain k qs j u v →
      plain k ps j u v = moved k ps r (p.idxOf x) j u v := by
    intro j u v
    by_cases eq : j = r
    · subst j
      simpa [plain,moved,a,d] using shared perm x hx bad u v
    · simp [plain,moved,eq]
  have yes := (ok ps hp).1
  rw [between c keep same, (ok ps hp).2 r hr _ hi] at yes
  contradiction

theorem distinguish (ok : Correct k b c) (hp : Valid k b ps) (hq : Valid k b qs)
    (same : path (plain k ps) c = path (plain k qs) c) : ps = qs := by
  apply List.ext_getElem (hp.1.trans hq.1.symm)
  intro r a d
  have hr : r < b := by rw [← hp.1]; exact a
  have u := List.getElem?_eq_getElem a
  have v := List.getElem?_eq_getElem d
  have pp := hp.2 ps[r] (List.getElem_mem a)
  have qq := hq.2 qs[r] (List.getElem_mem d)
  apply List.ext_getElem (pp.length_eq.trans qq.length_eq.symm)
  intro i l _
  have hx := List.mem_range.mp (pp.subset (List.getElem_mem l))
  have eq := Nat.le_antisymm (earlier ok hp same r hr u v _ hx)
    (earlier ok hq same.symm r hr v u _ hx)
  rw [(pp.nodup_iff.mpr List.nodup_range).idxOf_getElem i l] at eq
  have z := List.getElem_idxOf (List.idxOf_lt_length_of_mem (qq.symm.subset (List.mem_range.mpr hx)))
  simp only [eq] at z
  exact z.symm

private def leaves : Tree → List (List Bool)
  | .leaf _ => [[]]
  | .ask _ _ _ l r => (leaves l).map (true :: ·) ++ (leaves r).map (false :: ·)

private theorem reached (o : Oracle) (t : Tree) : path o t ∈ leaves t := by
  induction t with
  | leaf => simp [path,leaves]
  | ask j x y l r il ir =>
    cases h : o j x y <;> simp [path,leaves,h,il,ir]

private theorem capacity (t : Tree) : (leaves t).length ≤ 2 ^ depth t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask _ _ _ l r il ir =>
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left (depth l) (depth r))
    have b := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right (depth l) (depth r))
    simp only [leaves,List.length_append,List.length_map,depth,Nat.pow_succ]
    omega

theorem lower (ok : Correct k b c) : fact k ^ b ≤ 2 ^ depth c := by
  obtain ⟨ts,nd,len,h⟩ := MeldLower.inputs k b
  have dis : (ts.map (fun ps => path (plain k ps) c)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb ne e => ne (distinguish ok (h _ ha) (h _ hb) e)) nd)
  have sub : ts.map (fun ps => path (plain k ps) c) ⊆ leaves c := by
    intro y hy
    obtain ⟨ps,_,rfl⟩ := List.mem_map.mp hy
    exact reached _ c
  simpa [len] using Nat.le_trans (dis.length_le_of_subset sub) (capacity c)

/-- The other b-1 targets in the quota group are all early.
Their contribution cancels against the increase in quota. -/
theorem quota (positive : 0 < b) (i copies : Nat) :
    (b-1) + copies < b+i ↔ copies < i+1 := by omega

theorem earlyTarget (positive : 0 < b) (i : Nat) (p : List Nat)
    (m : Option Nat) (hi : i < k) (perm : p.Perm (List.range k)) :
    (b-1) + (p.filter (fun u => decide (price k p m u < price k p m (k+i)))).length
      < b+i ↔ m = some i :=
  (quota positive i _).trans (target k i p m hi perm)

theorem logarithmic {m l : Nat} (large : 2^l ≤ m)
    (ok : Correct (2*m) b c) : l*m*b ≤ depth c := by
  have h := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans (Nat.pow_le_pow_left large m) (growth m)) b)
    (lower ok)
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc] at h
  exact Nat.le_of_not_gt fun bad => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) bad)

end LinearMatroid.SharedBoundary
