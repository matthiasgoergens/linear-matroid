import LinearMatroid.SpanSlots
import LinearMatroid.SampleMass

/-! Independent cuts, and sampling on the sum of the two true-side ranks.
All probabilities are cleared by the sample-space cardinality. -/
namespace LinearMatroid.SpanSlots
open RectangleSpan

variable {α : Type}

def cumulative (f : Cuts α) : Cuts α := fun j x => ∃ i, i ≤ j ∧ f i x

theorem nested (f : Cuts α) (i j : Nat) (ij : i ≤ j) :
    Sub (cumulative f i) (cumulative f j) := by
  rintro x ⟨k,h,e⟩
  exact ⟨k,Nat.le_trans h ij,e⟩

theorem uncross (M N : Rank α) (w f : Cuts α)
    (sorted : ∀ i j, i ≤ j → Sub (w i) (w j))
    (sound : ∀ i, ok M N w i (f i)) (j : Nat) :
    ok M N w j (cumulative f j) := by
  constructor
  · rintro B h x ⟨i,ij,e⟩
    exact (sound i).1 B (fun z hz => h z (sorted i j ij z hz)) x e
  · intro B h x hx
    exact (sound j).2 B h x (fun e => hx ⟨j,Nat.le_refl _,e⟩)

open SampleMass
def mask (s : List Nat) : Mask Nat := fun x => x ∈ s

/-- Residual unit marginals on the whole sample. -/
def misses (F : Mask Nat → Nat) (s : List Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (F (add x (mask s)) - F (mask s)) + misses F s xs

theorem sampling (F : Mask Nat → Nat)
    (mono : ∀ A B, Sub A B → F A ≤ F B)
    (dim : ∀ x A B, Sub A B → F (add x B) - F B ≤ F (add x A) - F A)
    (q : Nat) (xs : List Nat) :
    mass q (fun s => misses F s xs + q * F (fun _ => False)) xs ≤
      mass q (fun s => q * F (mask s)) xs := by
  induction xs with
  | nil => simp [mass,misses,show mask [] = fun _ => False by funext z; simp [mask]]
  | cons x xs ih =>
    let cost := fun s => misses F s xs + q * F (fun _ => False)
    let gain := fun s => F (add x (mask s)) - F (mask s)
    have eq (s : List Nat) : mask (x::s) = add x (mask s) := by
      funext z; simp [mask,add]
    have sub (s : List Nat) : Sub (mask s) (mask (x::s)) :=
      fun _ e => List.mem_cons_of_mem _ e
    have smaller (s ts : List Nat) : misses F (x::s) ts ≤ misses F s ts := by
      induction ts with
      | nil => exact Nat.le_refl _
      | cons z zs hh => exact Nat.add_le_add (dim z _ _ (sub s)) hh
    have skip (s : List Nat) : misses F s (x::xs) + q * F (fun _ => False) =
        gain s + cost s := by unfold cost gain; rw [misses,Nat.add_assoc]
    have keep (s : List Nat) : misses F (x::s) (x::xs) + q * F (fun _ => False) ≤ cost s := by
      have same : add x (mask (x::s)) = mask (x::s) := by
        funext z; simp [mask,add]
      rw [misses,same,Nat.sub_self,Nat.zero_add]
      exact Nat.add_le_add_right (smaller s xs) _
    have inc (s : List Nat) : q * F (mask (x::s)) = q * gain s + q * F (mask s) := by
      rw [eq,← Nat.mul_add]
      unfold gain
      rw [Nat.sub_add_cancel (mono (mask s) (add x (mask s)) (fun _ e => Or.inr e))]
    rw [mass,mass]
    rw [funext skip,funext inc,SampleMass.add q gain cost,
      SampleMass.add q (fun s => q * gain s) (fun s => q * F (mask s)),
      scale q q gain,Nat.mul_add]
    have h := SampleMass.mono q _ cost xs (fun s _ => keep s)
    change mass q cost xs ≤ _ at ih
    have := Nat.mul_le_mul_left q ih
    omega


/-- A sample asks at most its own size. Count the still active labels
against *this sample's* rank increase, with common denominators cleared. -/
theorem residual (F : Mask Nat → Nat)
    (mono : ∀ A B, Sub A B → F A ≤ F B)
    (dim : ∀ x A B, Sub A B → F (add x B) - F B ≤ F (add x A) - F A)
    (q : Nat) (xs : List Nat) (active : List Nat → Nat)
    (bound : ∀ s, s.Sublist xs → active s ≤ misses F s xs) :
    mass q active xs ≤ q * mass q (fun s => F (mask s) - F (fun _ => False)) xs := by
  have h := sampling F mono dim q xs
  let gain := fun s => F (mask s) - F (fun _ => False)
  have eq (s : List Nat) : q * F (mask s) = q * gain s + q * F (fun _ => False) := by
    rw [← Nat.mul_add]
    unfold gain
    rw [Nat.sub_add_cancel (mono (fun _ => False) (mask s) (fun _ e => False.elim e))]
  rw [funext eq,SampleMass.add,SampleMass.add q (fun s => q * gain s)
    (fun _ => q * F (fun _ => False)),scale q q gain] at h
  exact Nat.le_trans (SampleMass.mono q _ _ xs bound) (Nat.le_of_add_le_add_right h)

/-- Summed work after the first round, in units of a common denominator.
The last round samples at rate one. -/
theorem telescope (cost gain live denom : Nat → Nat) (b : Nat)
    (pos : ∀ i, 0 < denom i)
    (rate : ∀ i, denom i ≤ b * denom (i+1))
    (sample : ∀ i, denom (i+1) * cost (i+1) ≤ live i)
    (residualBound : ∀ i, live i ≤ (denom i - 1) * gain i) (t : Nat) :
    ((List.range t).map (fun i => cost (i+1))).sum ≤
      b * ((List.range t).map gain).sum := by
  induction t with
  | zero => simp
  | succ i ih =>
    have le : cost (i+1) ≤ b * gain i := by
      apply Nat.le_of_mul_le_mul_left _ (pos (i+1))
      refine Nat.le_trans (sample i) (Nat.le_trans (residualBound i) ?_)
      rw [← Nat.mul_assoc,Nat.mul_comm (denom (i+1)) b]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) (rate i))
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.mul_add]
    exact Nat.add_le_add ih le

end LinearMatroid.SpanSlots
