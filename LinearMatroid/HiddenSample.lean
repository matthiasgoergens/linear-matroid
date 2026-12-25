import LinearMatroid.HiddenFrame
import LinearMatroid.Repair

/-! Sampling hidden short explanations, with one common coin per label. -/
namespace LinearMatroid.HiddenSample
open Classical Repair HiddenFrame
noncomputable section
variable {α : Type}

theorem bundle (c : Nat) (xs : List α) (nd : xs.Nodup)
    (ys : List α) (uniq : ys.Nodup) (sub : ys ⊆ xs)
    (f : Mask α → Nat) (free : ∀ y ∈ ys, ∀ s, f (add y s) = f s) :
    massD c xs f = (c+1)^ys.length *
      massD c xs (fun s => if ∀ y ∈ ys, s y then f s else 0) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp uniq
    let g := fun s : Mask α => if ∀ z ∈ ys, s z then f s else 0
    have same (s : Mask α) : g (add y s) = g s := by
      have eq : (∀ z ∈ ys, add y s z) ↔ ∀ z ∈ ys, s z := by
        unfold add; grind
      simp only [g,eq,free y (by simp)]
    have a := ih nd' (fun _ h => sub (by simp [h])) (fun z h => free z (by simp [h]))
    have e (s : Mask α) : (if s y then g s else 0) =
        if ∀ z ∈ y::ys, s z then f s else 0 := by
      simp only [g,List.forall_mem_cons]; split <;> simp_all
    rw [a,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    have eq := coin c xs nd y (sub (by simp)) g same
    simp only [e] at eq
    exact congrArg (fun z => (c+1)^ys.length * z) eq

/-- A sampled failure raises the defect even when charged in the
presence of earlier sampled failures and their hidden endpoints. -/
theorem spend (M N : Rank α) (x : α) (small middle large : Mask α)
    (sub : Sub small middle) (sup : Sub middle large)
    (miss : ¬ Sp M large x) (good : Sp N small x) :
    M.r middle + N.r (add x middle) + 1 ≤ M.r (add x middle) + N.r middle :=
  HiddenFrame.charge M N middle x (fun h => miss (up h sup)) (up good sub)

/-- Repeatedly contracting omitted rows forces some round to
preserve all the endpoints. The witnesses to failure are distinct. -/
theorem retry (targets failed : List α) (short : targets.length < failed.length)
    (unique : failed.Nodup) (bad : failed ⊆ targets) : False :=
  Nat.not_le_of_gt short (unique.length_le_of_subset bad)

/-- When a row basis loses at most s slots, absorbing the omissions
in the next round spends at most s more contractions. -/
theorem omitted (r total frozen rows rankCost sampled : Nat)
    (basis : total = r) (fill : rows + rankCost = r)
    (bound : rankCost ≤ frozen + sampled) :
    total ≤ frozen + rows + sampled := by omega

end
end LinearMatroid.HiddenSample

namespace LinearMatroid.HiddenSample
/-- With z the maximum of zero and every nomination score, the
best retry pays for a constant fraction of the eligible outsiders. -/
theorem budget (h w : Nat → Nat) (k z g : Nat)
    (step : ∀ i, i < k → h (i+1) ≤ h i + w i)
    (score : ∀ i, i ≤ k → w i ≤ 3*h i + z)
    (last : g ≤ w k) : g ≤ 4^k*(3*h 0 + z) := by
  have bound (i : Nat) (le : i ≤ k) : 3*h i + z ≤ 4^i*(3*h 0 + z) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := step i le
      have := score i (by omega)
      specialize ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (4^i),Nat.mul_assoc]
      omega
  exact Nat.le_trans last (Nat.le_trans (score k (Nat.le_refl _)) (bound k (Nat.le_refl _)))

/-- Common integer units for the expected sizes and target saving a. -/
theorem recurse (n a h z training finish : Nat)
    (enough : a ≤ 3*h + z) (suspend : 12*h ≤ a)
    (pay : 8*training ≤ a) (core : 2*finish + z ≤ 2*n) :
    4*(training + finish) + a ≤ 4*n := by omega
end LinearMatroid.HiddenSample
