import Std

/-! Pruning the candidate graph of hidden pivotal pairs. Edges include
the diagonal. A probe assigns atoms, injectively on released labels. -/
namespace LinearMatroid.PairPruning
variable {α β : Type}

/-- Unless the middle vertex is discarded, probes separate every open
wedge. Hence the square of the new relation lies in the old one. -/
theorem square (old new : α → α → Prop) (release : β → α → Prop)
    (atom : β → α → α)
    (separate : ∀ i a b, release i a → release i b → atom i a = atom i b → a = b)
    (kept : ∀ i a b, a ≠ b → new a b → release i a → atom i a = atom i b)
    (sym : ∀ a b, new a b → new b a)
    (diag : ∀ a, old a a)
    (sub : ∀ a b, new a b → old a b)
    (hit : ∀ x y z, new x y → new y z → ¬old x z →
      ∃ i, release i x ∧ release i z)
    (x y z : α) (xy : new x y) (yz : new y z) : old x z := by
  by_cases e : x = y
  · exact e.symm ▸ sub y z yz
  by_cases f : z = y
  · exact f.symm ▸ sub x y xy
  apply Classical.byContradiction
  intro no
  obtain ⟨i,hx,hz⟩ := hit x y z xy yz no
  have eq := separate i x z hx hz
    ((kept i x y e xy hx).trans (kept i z y f (sym y z yz) hz).symm)
  exact no (eq ▸ diag x)

def Steps (R : Nat → α → α → Prop) (t : Nat) :=
  ∀ j, j < t → ∀ x y z, R (j+1) x y → R (j+1) y z → R j x z

theorem shortcut (R : Nat → α → α → Prop) (t : Nat) (steps : Steps R t)
    (p : Nat → α) (m : Nat) (walk : ∀ i, i < m → R t (p i) (p (i+1)))
    (diag : ∀ i, R t (p i) (p i)) (a b : Nat) (ab : a ≤ b) (bm : b ≤ m)
    (j : Nat) (le : j ≤ t) (len : b-a ≤ 2^j) : R (t-j) (p a) (p b) := by
  induction j generalizing a b with
  | zero =>
    simp only [Nat.sub_zero]
    rw [Nat.pow_zero] at len
    by_cases e : a = b
    · subst b; exact diag _
    rw [show b = a+1 by omega]
    exact walk _ (by omega)
  | succ j ih =>
    rw [Nat.pow_succ] at len
    let c := min b (a + 2^j)
    apply steps _ (by omega) (p a) (p c) (p b)
    · rw [show t-(j+1)+1 = t-j by omega]
      exact ih _ _ (by unfold c; omega) (by unfold c; omega) (by omega) (by unfold c; omega)
    · rw [show t-(j+1)+1 = t-j by omega]
      exact ih _ _ (by unfold c; omega) bm (by omega) (by unfold c; omega)

/-- A simple path cannot escape the initial neighbourhood of its start. -/
theorem localPath (R : Nat → α → α → Prop) (t : Nat) (steps : Steps R t)
    (p : Nat → α) (m : Nat) (walk : ∀ i, i < m → R t (p i) (p (i+1)))
    (diag : ∀ i, R t (p i) (p i))
    (simple : ∀ i j, i ≤ m → j ≤ m → p i = p j → i = j)
    (xs : List α) (bound : xs.length ≤ 2^t)
    (hood : ∀ x, R 0 (p 0) x → x ∈ xs) : p m ∈ xs := by
  have near (i : Nat) (l : i ≤ m) (h : i ≤ 2^t) : p i ∈ xs := by
    apply hood
    simpa using shortcut R t steps p m walk diag 0 i (by omega) l t (by omega) (by omega)
  by_cases h : m ≤ 2^t
  · exact near m (by omega) h
  let ys := List.range (2^t+1)
  have aux (zs : List Nat) (nd : zs.Nodup) (sm : ∀ i ∈ zs, i ≤ m) :
      (zs.map p).Nodup := by
    induction zs with
    | nil => simp
    | cons i tail ih =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨?_, ih rest (fun j hj => sm j (by simp [hj]))⟩
      intro mem
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      have e := simple j i (sm j (by simp [hj])) (sm i (by simp)) eq
      exact fresh (e ▸ hj)
  have nd := aux ys List.nodup_range (fun i hi => by have := List.mem_range.mp hi; omega)
  have sub : ys.map p ⊆ xs := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    exact near i (by omega) (by omega)
  have := List.Nodup.length_le_of_subset nd sub
  simp [ys] at this
  omega

end LinearMatroid.PairPruning
