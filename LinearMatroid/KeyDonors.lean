import LinearMatroid.BlockReplay
import LinearMatroid.ReceiptCut

/-! Simultaneous cutoff witnesses. One coin per key, one veto list per
target. Targets belonging to the same key may have different veto lists. -/
namespace LinearMatroid.KeyDonors
open Classical LocalOrder Repair
noncomputable section
variable {α ι : Type}

def take (k : α → ι) (J : α → List ι) (s : Mask ι) (x : α) :=
  s (k x) ∧ ¬ ReceiptCut.hit J s x

def count (k : α → ι) (J : α → List ι) (s : Mask ι) : List α → Nat
  | [] => 0
  | x::xs => (if take k J s x then 1 else 0) + count k J s xs

theorem flat (c : Nat) (is : List ι) (n : Nat) :
    massD c is (fun _ => n) = (c+1)^is.length*n := by
  induction is with
  | nil => simp [massD]
  | cons i is ih =>
    rw [massD,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (c+1),Nat.mul_assoc,
      Nat.add_mul,Nat.one_mul]

theorem many (k : α → ι) (J : α → List ι) (xs : List α)
    (is : List ι) (nd : is.Nodup) (full : ∀ i, i ∈ is) (c : Nat)
    (small : ∀ x ∈ xs, 2*(J x).length ≤ c+1)
    (safe : ∀ x ∈ xs, k x ∉ J x) :
    (c+1)^is.length * xs.length ≤
      2*(c+1) * massD c is (fun s => count k J s xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun y h => small y (by simp [h])) (fun y h => safe y (by simp [h]))
    let f := fun s : Mask ι => if s (k x) then 1 else 0
    let g := fun s => if take k J s x then 1 else 0
    have free (i) (m : i ∈ J x) (s) : f (add i s) = f s := by
      have ne : k x ≠ i := fun e => safe x (by simp) (e.symm ▸ m)
      simp [f,add,ne]
    have h := ReceiptCut.unionBound c is nd f (J x) (fun i _ => full i) free
    have h' := Nat.le_trans (Nat.mul_le_mul_left 2 h)
      (by rw [← Nat.mul_assoc 2 (J x).length]; exact Nat.mul_le_mul_right _ (small x (by simp)))
    rw [Nat.mul_left_comm] at h'
    have z := Nat.le_of_mul_le_mul_left h' (Nat.succ_pos c)
    have e (s : Mask ι) : f s = (if ∃ i ∈ J x, s i then f s else 0) + g s := by
      by_cases b : ∃ i ∈ J x, s i <;> simp only [f,g,take,ReceiptCut.hit,b] <;> simp
    have eq := congrArg (massD c is) (funext e)
    rw [plus] at eq
    have half : massD c is f ≤ 2 * massD c is g := by omega
    have hit := coin c is nd (k x) (full _) (fun _ => 1) (by simp)
    rw [flat,Nat.mul_one] at hit
    have h1 : (c+1)^is.length ≤ 2*(c+1)*massD c is g := by
      rw [hit,Nat.mul_comm 2 (c+1),Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ half
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    change _ ≤ 2*(c+1)*massD c is (fun s => g s + count k J s xs)
    rw [plus,Nat.mul_add]
    exact Nat.add_le_add h1 ih

theorem charge (k : α → ι) (J : α → List ι) (xs : List α)
    (is : List ι) (nd : is.Nodup) (full : ∀ i, i ∈ is) (c e : Nat)
    (small : ∀ x ∈ xs, 2*(J x).length ≤ c+1)
    (safe : ∀ x ∈ xs, k x ∉ J x)
    (budget : ∀ s, count k J s xs ≤ e) :
    xs.length ≤ 2*(c+1)*e := by
  have h := Nat.le_trans (many k J xs is nd full c small safe)
    (Nat.mul_le_mul_left _ (Repair.mono c is _ (fun _ => e) budget))
  rw [flat,Nat.mul_left_comm] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (Nat.succ_pos c))

open PacketSplice SwapComponents

theorem outside {M : LinearMatroid.Rank α} {n : Nat} {id t w : α → Nat}
    (cap : ∀ z, id z < n) (high : ∀ z, t z ≤ w z)
    (x : α) (won : win M (key n id t) x) (lost : ¬win M w x) :
    t x < w x := by
  apply Classical.byContradiction
  intro no
  apply lost
  apply LinearMatroid.Rank.smaller _ won
  intro z p
  have := high z
  exact (lt cap t z x).mpr (.inl (by omega))

/-- All labels of a marker key have exact clocks. An unanchored
target cannot straddle its donor's time within its own key. -/
theorem noSelf (k : α → ι) (w t : α → Nat) (x y : α)
    (gap : w x < t y) (moved : t x < w x)
    (whole : ∀ a b, k a = k b → w a < t y → t y < w b → t a = w a) :
    ∀ z, t y < w z → k z ≠ k x := by
  intro z h eq
  exact Nat.ne_of_lt moved (whole x z eq.symm gap h)

theorem protectedTime (k : α → ι) (J : α → List ι) (s : Mask ι)
    (p : α → α → Prop) (w t : α → Nat) (xs : List α)
    (selected : ∀ x ∈ xs, take k J s x)
    (x : α) (hx : x ∈ xs) (y : α)
    (vetos : ∀ z, z = y ∨ p z y → t y < w z → k z ∈ J x) :
    liftTime p w t xs y = t y := by
  apply Nat.le_antisymm _ (bounds p w t xs y).1
  apply upper _ _ _ _ _ _ (Nat.le_refl _)
  intro z hz rel
  exact Nat.le_of_not_lt fun h => (selected x hx).2
    ⟨k z,vetos z rel h,(selected z hz).1⟩

end
end LinearMatroid.KeyDonors
