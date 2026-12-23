import LinearMatroid.Decision

/-! Integer weights for fixed-size objectives. The common shift is a
proof device. All comparisons on input labels have the same answers,
and every set of the same size gets the same additive correction. -/
namespace LinearMatroid.Signed
open Offline Decision

private def shift (w : Nat → Int) : IDs → Nat
  | [] => 0
  | x::xs => max (-w x).toNat (shift w xs)

def offset (xs : IDs) (w : Nat → Int) : Weight :=
  fun x => (w x + shift w xs).toNat

private theorem value (w : Nat → Int) {xs : IDs} {x : Nat} (hx : x ∈ xs) :
    (offset xs w x : Int) = w x + shift w xs := by
  have h : (-w x).toNat ≤ shift w xs := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      rw [shift]
      rcases List.mem_cons.mp hx with rfl | m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)
  unfold offset
  omega

theorem ordered (xs : IDs) (w : Nat → Int) {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) :
    offset xs w x ≤ offset xs w y ↔ w x ≤ w y := by
  have hx' := value w hx
  have hy' := value w hy
  omega

private theorem total {xs a : IDs} (w : Nat → Int) (ha : a ⊆ xs) :
    ((a.map (offset xs w)).sum : Int) =
      (a.map w).sum + (a.length : Int) * shift w xs := by
  induction a with
  | nil => simp
  | cons x ys ih =>
    have e := value w (ha (by simp : x ∈ x::ys))
    have t := ih (fun _ h => ha (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul,e,t]
    omega

theorem sum_le {xs a b : IDs} (w : Nat → Int) (ha : a ⊆ xs) (hb : b ⊆ xs)
    (len : a.length = b.length)
    (le : (a.map (offset xs w)).sum ≤ (b.map (offset xs w)).sum) :
    (a.map w).sum ≤ (b.map w).sum := by
  have left := total w ha
  have right := total w hb
  rw [len] at left
  omega

end LinearMatroid.Signed
