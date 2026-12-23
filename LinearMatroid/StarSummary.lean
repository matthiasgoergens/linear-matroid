import LinearMatroid.OddDescent
import LinearMatroid.OddPerm

/-! A one-way comparison summary for the two-star cut of K_(2,n).
The spanning-tree reduction to maximising the smaller weight of a
spoke pair is in BOUNDARY.md. Here we prove the comparison lower
bound for this optimisation with arbitrary summary values. -/
namespace LinearMatroid.StarSummary
open Offline OddRank

inductive Tree (α : Type) where
  | done (message : α)
  | ask (x y : Nat) (yes no : Tree α)

variable {α : Type}

def depth : Tree α → Nat
  | .done _ => 0
  | .ask _ _ l r => 1 + max (depth l) (depth r)

def run (p : IDs) : Tree α → α
  | .done m => m
  | .ask x y l r => if p.idxOf x ≤ p.idxOf y then run p l else run p r

def outputs : Tree α → List α
  | .done m => [m]
  | .ask _ _ l r => outputs l ++ outputs r

theorem reached (p : IDs) (t : Tree α) : run p t ∈ outputs t := by
  induction t with
  | done => simp [run,outputs]
  | ask x y l r il ir => simp only [run,outputs,List.mem_append]; split <;> simp [il,ir]

theorem capacity (t : Tree α) : (outputs t).length ≤ 2 ^ depth t := by
  induction t with
  | done => simp [outputs,depth]
  | ask _ _ l r il ir =>
    have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left (depth l) (depth r))
    have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_right (depth l) (depth r))
    simp only [outputs,List.length_append,depth,Nat.add_comm 1,Nat.pow_succ]
    omega

/-- The right star puts x,y above the entire left star and all others below.
Use distinct right weights within each band in a strict-order model. -/
def score (p : IDs) (x y z : Nat) :=
  min (p.idxOf z + 1) (if z = x ∨ z = y then p.length + 1 else 0)

def Correct (xs : IDs) (t : Tree α) (choose : α → Nat → Nat → Nat) :=
  ∀ p : IDs, p.Perm xs → ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
    ∀ z ∈ xs, score p x y z ≤ score p x y (choose (run p t) x y)

private theorem winner (p : IDs) (x y z : Nat) (hy : y ∈ p)
    (h : p.idxOf x < p.idxOf y) (best : score p x y y ≤ score p x y z) : z = y := by
  have := List.idxOf_lt_length_of_mem hy
  by_cases e : z = y
  · exact e
  by_cases f : z = x
  · subst z; simp [score] at best; omega
  · simp [score,e,f] at best

theorem separate {xs p q : IDs} {t : Tree α} {choose : α → Nat → Nat → Nat}
    (nd : xs.Nodup) (ok : Correct xs t choose)
    (hp : p.Perm xs) (hq : q.Perm xs) (ne : p ≠ q) : run p t ≠ run q t := by
  have dn := hp.nodup_iff.mpr nd
  obtain ⟨a,b,x,y,rfl,h⟩ := descent dn (hp.trans hq.symm) ne
  have hx : x ∈ xs := hp.subset (by simp)
  have hy : y ∈ xs := hp.subset (by simp)
  have d : x ≠ y := by intro e; subst x; omega
  have u := winner _ x y _ (hp.symm.subset hy) (forward a b x y dn)
    (ok _ hp x hx y hy d y hy)
  have v := ok _ hq x hx y hy d x hx
  intro eq
  rw [←eq,u] at v
  have := List.idxOf_lt_length_of_mem (hq.symm.subset hx)
  simp [score] at v
  omega

theorem lower {xs : IDs} {t : Tree α} {choose : α → Nat → Nat → Nat}
    (nd : xs.Nodup) (ok : Correct xs t choose) : fact xs.length ≤ 2 ^ depth t := by
  obtain ⟨ps,dp,len,mem⟩ := orders xs nd
  have dis : (ps.map (fun p => run p t)).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb => separate nd ok (mem _ ha) (mem _ hb)) dp)
  have sub : ps.map (fun p => run p t) ⊆ outputs t := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact reached p t
  simpa [len] using Nat.le_trans (dis.length_le_of_subset sub) (capacity t)

end LinearMatroid.StarSummary
