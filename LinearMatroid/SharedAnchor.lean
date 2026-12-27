import LinearMatroid.BlockSponsor

/-! A fresh colour at one scale, conditional on every other colour.
All counts below are for gains over the fixed old training answer. -/
namespace LinearMatroid.SharedAnchor
open Classical ReleaseTail BlockSponsor
noncomputable section
variable {α : Type}

/-- r i counts newly released rows of block i. f i S counts inside
gains if i is also switched on. The gated total counts inside gains
in the fresh training step. -/
theorem identity (p : Rat) (xs : List α) (nd : xs.Nodup)
    (r : α → Rat) (f : α → Mask α → Rat)
    (same : ∀ i S, f i (add i S) = f i S) :
    let d := fun i S => r i - f i S
    let empty : Mask α := fun _ => False
    mean p (totalPay (fun i => gated i (d i)) xs) xs empty =
      p * mean p (totalPay d xs) xs empty := by
  exact BlockSponsor.charge p (fun i T => r i - f i T) (by intros; simp [same]) xs nd

/-- The two training answers have the same forced rows outside the
fresh colour. Their lifted counts there lie in one release range. -/
theorem drift {before after forced base k₁ k₂ : Nat}
    (lo : base ≤ before + forced + k₁)
    (hi : after + forced ≤ base + k₂) :
    after - before ≤ k₁ + k₂ := by omega

/-- A pointwise cut bound yields a conditional mean bound without
any independence between the old anchor and the price order. -/
theorem conditional (p : Rat) (lo : 0 ≤ p) (hi : p ≤ 1)
    (xs : List α) (nd : xs.Nodup)
    (r : α → Rat) (f : α → Mask α → Rat)
    (same : ∀ i S, f i (add i S) = f i S)
    (w : Mask α → Rat)
    (bound : ∀ S, totalPay (fun i => gated i (fun T => r i - f i T)) xs S ≤ w S) :
    let empty : Mask α := fun _ => False
    p * mean p (totalPay (fun i T => r i - f i T) xs) xs empty ≤
      mean p w xs empty := by
  intro empty
  rw [← identity p xs nd r f same]
  suffices ∀ (ys : List α) (S : Mask α),
      mean p (totalPay (fun i => gated i (fun T => r i - f i T)) xs) ys S ≤
        mean p w ys S from this xs empty
  intro ys
  induction ys with
  | nil => exact bound
  | cons i ys ih => exact fun S => avgLe lo hi (ih S) (ih (add i S))

/-- The geometric charge when block sizes grow by sixteen and coin
rates halve. The last level can be cut off at any finite depth. -/
theorem bill (j : Nat) :
    ((List.range j).map (fun (i : Nat) => ((i:Rat)+1) / 2^i)).sum ≤
      4 - (2*(j:Rat)+4) / 2^j := by
  induction j with
  | zero => simp; grind
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [Rat.pow_succ]
    simp only [Rat.div_def, Rat.inv_mul_rev] at *
    grind

/-- A linear potential for population and a square-root potential
for work. s bounds the sum of child potentials via Cauchy-Schwarz. -/
theorem training {m n s v : Rat} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (children : v ≤ 2*m*(1/64 + 4/4096 + 2*64/4096))
    (cs : s*s ≤ 4*n*v) :
    8*v ≤ m ∧ 2*(s*s) ≤ n*m := by
  have small : 8*v ≤ m := by grind
  have := Rat.mul_nonneg hn (show 0 ≤ m-8*v by grind)
  grind

end
end LinearMatroid.SharedAnchor
