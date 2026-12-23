import LinearMatroid.OddDescent
import LinearMatroid.OddSwap
import LinearMatroid.OddPerm
import LinearMatroid.Comparison

/-! A shy rank split can isolate each rank. Reading only the union of
odd positions still forces the full sorting lower bound. -/
namespace LinearMatroid.OddRank
open Offline Decision

def cmp (p : IDs) : Comparison.Oracle := fun x y => decide (p.idxOf x ≤ p.idxOf y)

/-- One-based odd ranks have even zero-based positions. -/
def Correct (xs : IDs) (c : Code) :=
  ∀ p : IDs, p.Perm xs → ∀ x ∈ xs,
    (Comparison.run (cmp p) c).2 x = true ↔ p.idxOf x % 2 = 0

private def path (p : IDs) : Code → List Bool
  | .answer _ => []
  | .ask x y l r =>
    if cmp p x y then true :: path p l else false :: path p r

private def leaves : Code → List (List Bool)
  | .answer _ => [[]]
  | .ask _ _ l r => (leaves l).map (true :: ·) ++ (leaves r).map (false :: ·)

private theorem reached (p : IDs) (c : Code) : path p c ∈ leaves c := by
  induction c with
  | answer => simp [path,leaves]
  | ask x y l r il ir =>
    cases h : cmp p x y <;> simp [path,leaves,h,il,ir]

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
private theorem between {p q r : IDs} (c : Code)
    (h : ∀ u v, cmp p u v = cmp q u v → cmp p u v = cmp r u v)
    (e : path p c = path q c) :
    (Comparison.run (cmp p) c).2 = (Comparison.run (cmp r) c).2 := by
  induction c with
  | answer => rfl
  | ask u v l t il it =>
    cases hp : cmp p u v <;> cases hq : cmp q u v <;> simp [path,hp,hq] at e
    · have hr := h u v (hp.trans hq.symm)
      simpa [Comparison.run,←hr,hp] using it e
    · have hr := h u v (hp.trans hq.symm)
      simpa [Comparison.run,←hr,hp] using il e

private theorem separate {xs p q : IDs} {c : Code} (nd : xs.Nodup) (ok : Correct xs c)
    (hp : p.Perm xs) (hq : q.Perm xs) (ne : p ≠ q) : path p c ≠ path q c := by
  intro eq
  have dn := hp.nodup_iff.mpr nd
  obtain ⟨a,b,x,y,rfl,rev⟩ := descent dn (hp.trans hq.symm) ne
  have fwd := forward a b x y dn
  have h : ∀ u v, cmp (a ++ x::y::b) u v = cmp q u v →
      cmp (a ++ x::y::b) u v = cmp (a ++ y::x::b) u v := by
    intro u v same
    apply Bool.eq_iff_iff.mpr
    simp only [cmp,decide_eq_true_eq]
    apply swap_cmp _ _ _ _ _ _ dn
    intro bad
    have e := Bool.eq_iff_iff.mp same
    simp only [cmp,decide_eq_true_eq] at e
    rcases bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have hx := hp.subset (show x ∈ a ++ x::y::b by simp)
  have hr := ((List.Perm.swap x y b).append_left a).trans hp
  have same := ok _ hp x hx
  rw [between c h eq,ok _ hr x hx] at same
  have := swap_parity a b x y dn
  omega

theorem lower {xs : IDs} {c : Code} (nd : xs.Nodup) (ok : Correct xs c) :
    fact xs.length ≤ 2 ^ depth c := by
  obtain ⟨ps,dp,len,mem⟩ := orders xs nd
  have dis : (ps.map (fun p => path p c)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb => separate nd ok (mem _ ha) (mem _ hb)) dp)
  have sub : ps.map (fun p => path p c) ⊆ leaves c := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact reached p c
  simpa [len] using Nat.le_trans (dis.length_le_of_subset sub) (capacity c)

theorem superlinear (C k : Nat) (large : 2^(2*C) < k) {c : Code}
    (ok : Correct (List.range (2*k)) c) : C*(2*k) < depth c := by
  have bound := lower List.nodup_range ok
  rw [List.length_range] at bound
  have lt := Nat.pow_lt_pow_left large (n:=k) (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) large))
  rw [←Nat.pow_mul, Nat.mul_comm 2 C, Nat.mul_assoc] at lt
  exact Nat.lt_of_not_ge fun bad => (Nat.not_lt_of_ge
    (Nat.le_trans (growth k) (Nat.le_trans bound (Nat.pow_le_pow_right (by decide) bad)))) lt

end LinearMatroid.OddRank

namespace LinearMatroid.OddRank
open Offline Decision

/-- Operational semantics on the sorted order. Split off one minimum,
empty that singleton from the indicated end and alternate. The only
observable result is the union of the minimum pops. -/
def splitOnes : Bool → IDs → IDs
  | _, [] => []
  | low, x::xs =>
    let rest := splitOnes (!low) xs
    if low then x::rest else rest

theorem split_spec (p : IDs) (nd : p.Nodup) (x : Nat) (hx : x ∈ p) (low : Bool) :
    x ∈ splitOnes low p ↔ p.idxOf x % 2 = (if low then 0 else 1) := by
  induction p generalizing low with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases e : x = y
    · subst y
      have sub (l : IDs) (b : Bool) : splitOnes b l ⊆ l := by
        induction l generalizing b with
        | nil => exact List.Subset.refl _
        | cons z zs rec =>
          cases b
          · exact fun _ h => .tail _ (rec true h)
          · exact List.cons_subset_cons _ (rec false)
      have no : x ∉ splitOnes true ys := fun m => fresh (sub ys true m)
      cases low <;> simp [splitOnes,no]
    have h := ih tail ((List.mem_cons.mp hx).resolve_left e)
    cases low <;> simp [splitOnes,List.idxOf_cons,e,Ne.symm e,h] <;> omega

theorem split_lower {xs : IDs} {c : Code} (nd : xs.Nodup)
    (ok : ∀ p : IDs, p.Perm xs → ∀ x ∈ xs,
      (Comparison.run (cmp p) c).2 x = true ↔ x ∈ splitOnes true p) :
    fact xs.length ≤ 2 ^ depth c := by
  apply lower nd
  intro p hp x hx
  exact (ok p hp x hx).trans (split_spec p (hp.nodup_iff.mpr nd) x (hp.symm.subset hx) true)

end LinearMatroid.OddRank
