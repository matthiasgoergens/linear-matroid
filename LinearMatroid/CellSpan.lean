import LinearMatroid.SampleCut
import LinearMatroid.ActiveSpan

namespace LinearMatroid.CellSpan
open Classical SampleCut
noncomputable section
variable {α : Type}

def outside (r : Mask α → Nat) (x : α) (S : Mask α) :=
  r (add x S) - r S

def inside (r : Mask α → Nat) (x : α) (S : Mask α) :=
  r S - r (fun y => S y ∧ y ≠ x)

theorem fair (r : Mask α → Nat) (xs : List α) (x : α) (hx : x ∈ xs) :
    mass xs (outside r x) = mass xs (inside r x) := by
  rw [← symmetry xs x hx (inside r x)]
  congr 1
  funext S
  by_cases h : S x
  · have a : add x S = S := by
      funext y; by_cases e : y = x <;> simp [add,e,h]
    have b : (fun y => SampleCut.flip x S y ∧ y ≠ x) = SampleCut.flip x S := by
      funext y; by_cases e : y = x <;> simp [SampleCut.flip,e,h]
    simp only [outside,inside,a,b,Nat.sub_self]
  · have a : SampleCut.flip x S = add x S := by
      funext y; by_cases e : y = x <;> simp [SampleCut.flip,add,e,h]
    have b : (fun y => add x S y ∧ y ≠ x) = S := by
      funext y; by_cases e : y = x <;> simp [add,e,h]
    simp only [outside,inside,a,b]

def bill (f : α → Mask α → Nat) (xs : List α) (S : Mask α) :=
  (xs.map (fun x => f x S)).sum

theorem identity (r : Mask α → Nat) (xs ys : List α) (sub : ∀ x ∈ ys, x ∈ xs) :
    mass xs (bill (outside r) ys) = mass xs (bill (inside r) ys) := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    have e (f : α → Mask α → Nat) :
        bill f (x::ys) = fun S => f x S + bill f ys S := by rfl
    rw [e,e,linear,linear,fair r xs x (sub x (by simp)), ih (by simp_all)]

theorem losses (r : Mask α → Nat) (mono : ∀ A B, Sub A B → r A ≤ r B)
    (dr : ∀ A B x, Sub A B → r (add x B) + r A ≤ r (add x A) + r B)
    (S T : Mask α) (sub : Sub T S) (xs : List α) (nd : xs.Nodup)
    (avoid : ∀ x ∈ xs, ¬ T x) :
    r T + bill (inside r) xs S ≤ r S := by
  induction xs generalizing T with
  | nil => exact mono T S sub
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have miss := avoid x (by simp)
    have rest : ∀ y ∈ xs, ¬ T y := fun y h => avoid y (by simp [h])
    let D := fun y => S y ∧ y ≠ x
    change r T + ((r S - r D) + bill (inside r) xs S) ≤ r S
    by_cases h : S x
    · have e : add x D = S := by
        funext y; by_cases z : y = x <;> simp [D,add,z,h]
      have step := dr T D x (fun y hy => ⟨sub y hy,fun z => miss (z ▸ hy)⟩)
      rw [e] at step
      have := mono D S (fun _ a => a.1)
      have more : Sub (add x T) S := by
        intro y hy
        rcases hy with z|z
        · exact z.symm ▸ h
        · exact sub y z
      have := ih (add x T) more tail
        (fun y hy v => v.elim (fun z => fresh (z ▸ hy)) (rest y hy))
      omega
    · have e : D = S := by
        funext y; by_cases z : y = x <;> simp [D,z,h]
      rw [e,Nat.sub_self,Nat.zero_add]
      exact ih T sub tail rest

theorem budget (r : Mask α → Nat) (mono : ∀ A B, Sub A B → r A ≤ r B)
    (dr : ∀ A B x, Sub A B → r (add x B) + r A ≤ r (add x A) + r B)
    (xs : List α) (nd : xs.Nodup) :
    mass xs (bill (outside r) xs) ≤ mass xs r := by
  rw [identity r xs xs (by simp)]
  suffices ∀ (l : List α) (f g : Mask α → Nat), (∀ S, f S ≤ g S) → mass l f ≤ mass l g by
    apply this
    intro S
    have := losses r mono dr S (fun _ => False) (by intro x h; contradiction)
      xs nd (by simp)
    omega
  intro l
  induction l with
  | nil => exact fun _ _ h => h _
  | cons x l ih =>
    intro f g le
    exact Nat.add_le_add (ih f g le) (ih _ _ (fun S => le (SampleCut.flip x S)))

end
end LinearMatroid.CellSpan

namespace LinearMatroid.CellSpan
open ActiveSpan
variable {α : Type}

/-- The pilot representative preserves the value of every extension. -/
theorem extend (f : Cost α) (a b c : S α) (sub : inc a b) (eq : f.r a = f.r b) :
    f.r (join a c) = f.r (join b c) := by
  have := f.dim a b c sub
  have := f.mono (a := join a c) (b := join b c) (fun x h => Or.imp (sub x) id h)
  omega

/-- All rows can be solved at the same frozen pilot. The final
accumulator contains their reports, so adjoining full rows is free. -/
theorem assemble (f : Cost α) (a b : S α) (sub : inc a b)
    (l : List (Pair α))
    (cert : ∀ i ∈ l, inc i.2 i.1 ∧ inc i.2 b ∧
      f.r (join a i.2) = f.r (join a i.1)) :
    f.r (collect b l Prod.fst) = f.r b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨yx,yb,eq⟩ := cert i (by simp)
    have z := extend f (join a i.2) (join a i.1) b
      (fun x h => Or.imp_right (yx x) h) eq
    have eq₁ : join (join a i.2) b = b := by
      funext x; apply propext; unfold inc join at *; grind
    have eq₂ : join (join a i.1) b = join b i.1 := by
      funext x; apply propext; unfold inc join at *; grind
    rw [eq₁,eq₂] at z
    exact (ih (join b i.1) (fun x h => Or.inl (sub x h)) (by
      intro j hj
      obtain ⟨p,q,r⟩ := cert j (by simp [hj])
      exact ⟨p,fun x h => Or.inl (q x h),r⟩)).trans z.symm

end LinearMatroid.CellSpan
