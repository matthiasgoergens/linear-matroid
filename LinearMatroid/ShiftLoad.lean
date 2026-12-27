import Std

/-! Disjoint shift addresses and recovery of a packet digit from local
price information. See SHIFT_LOAD.md. -/
namespace LinearMatroid.ShiftLoad

/-- A collection of small groups can witness only as many different
packet addresses as there are ordered within-group pairs. -/
theorem addresses {α β : Type} (groups : List (List α)) (small : Nat)
    (bound : ∀ g ∈ groups, g.length ≤ small) (addr : α → α → β)
    (seen : List β) (nd : seen.Nodup)
    (witness : ∀ z ∈ seen, ∃ g ∈ groups, ∃ x ∈ g, ∃ y ∈ g, addr x y = z) :
    seen.length ≤ (groups.map List.length).sum * small := by
  let pairs (g : List α) := g.flatMap fun x => g.map (addr x)
  have aux (g : List α) (xs : List α) :
      (xs.flatMap fun x => g.map (addr x)).length = xs.length * g.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  have sub : seen ⊆ groups.flatMap pairs := by
    intro z h
    obtain ⟨g,m,x,a,y,b,rfl⟩ := witness _ h
    exact List.mem_flatMap.mpr ⟨g,m,List.mem_flatMap.mpr ⟨x,a,List.mem_map_of_mem b⟩⟩
  apply Nat.le_trans (nd.length_le_of_subset sub)
  clear sub witness
  induction groups with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp bound
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (aux g g)) (Nat.mul_le_mul_left _ le)) (ih tail)

/-- L is local volume, u is the scaled price q*p, and j is a digit.
The allowance at each end is one quarter of a digit. -/
def Fits (L u j : Nat) : Prop :=
  4 * (j*L) ≤ 4*u + L ∧ 4*u ≤ 4*((j+1)*L) + L

theorem pin {L u j a b : Nat} (lo : a ≤ u) (hi : u ≤ b)
    (before : 4 * (j*L) ≤ 4*a + L) (after : 4*b ≤ 4*((j+1)*L) + L) :
    Fits L u j := by unfold Fits; omega

theorem adjacent {L u i j : Nat} (pos : 0 < L)
    (a : Fits L u i) (b : Fits L u j) : j ≤ i+1 := by
  unfold Fits at *
  apply Classical.byContradiction
  intro diff
  have := Nat.mul_le_mul_right L (show (i+1)+1 ≤ j by omega)
  rw [Nat.succ_mul] at this
  omega

theorem two_digits {L u : Nat} (pos : 0 < L) (xs : List Nat)
    (nd : xs.Nodup) (ok : ∀ j ∈ xs, Fits L u j) : xs.length ≤ 2 := by
  match xs with
  | [] | [_] => simp
  | i::j::xs =>
    have a := ok i (by simp)
    have b := ok j (by simp)
    have ne : i ≠ j := by intro eq; subst j; simp at nd
    apply nd.length_le_of_subset (l₂ := [i,j])
    intro k m
    have c := ok _ m
    have := adjacent pos a b
    have := adjacent pos b a
    have := adjacent pos a c
    have := adjacent pos c a
    have := adjacent pos b c
    have := adjacent pos c b
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

/-- Count digit assignments for a fixed choice of price witnesses. -/
def words : List (List Nat) → List (List Nat)
  | [] => [[]]
  | js::rest => js.flatMap fun j => (words rest).map (j :: ·)

theorem count (options : List (List Nat)) (ok : ∀ js ∈ options, js.length ≤ 2) :
    (words options).length ≤ 2^options.length := by
  induction options with
  | nil => decide
  | cons js rest ih =>
    obtain ⟨h,g⟩ := List.forall_mem_cons.mp ok
    have aux (ys : List Nat) : (words (ys::rest)).length =
        (words rest).length * ys.length := by
      induction ys with
      | nil => simp [words]
      | cons j ys step =>
        simp only [words,List.flatMap_cons,List.length_append,List.length_map,
          List.length_cons,Nat.mul_succ] at step ⊢
        omega
    rw [aux,List.length_cons,Nat.pow_succ]
    exact Nat.mul_le_mul (ih g) h

end LinearMatroid.ShiftLoad
