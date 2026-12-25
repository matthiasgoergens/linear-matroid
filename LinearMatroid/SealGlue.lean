import LinearMatroid.ExchangeCuts

namespace LinearMatroid.Runnable.ExchangeCuts

variable {r : List Nat → Nat} (law : Lawful r)
include law

/-- Any basis of a restriction gives the same contraction as its ground. -/
theorem replacePrefix {C E B : List Nat} (b : Basis r C E B) (T : List Nat) :
    r (T ++ (B ++ C)) = r (T ++ (E ++ C)) := by
  have h := spanAll law E (T ++ (B ++ C)) (by
    intro x hx
    have a := law.diminish x (B ++ C) (T ++ (B ++ C)) (by simp; grind)
    have m := mono law (A := x :: (B ++ C)) (B := E ++ C)
      (by have := b.1; intro i; simp; grind)
    have := b.2.2.2
    omega)
  rw [← h]
  apply law.ext
  have := b.1
  intro x; simp; grind

/-- Glue independent predictions on two projections across a directed
cut. Neither local basis has to optimise any weight order. -/
theorem sealGlue {C E B : List Nat} (b : Basis r C E B) (p : Nat → Bool)
    (forward : ∀ x y, Exchange r C E B x y → p y = true → p x = true)
    (L R : List Nat)
    (left : Basis r (B.filter (fun x => !p x) ++ C) (E.filter p) L)
    (right : Basis r (B.filter p ++ C) (E.filter (fun x => !p x)) R) :
    Basis r C E (L ++ R) := by
  let q := fun x => !p x
  have t := (tight law b p).mpr forward
  have pre : Basis r C (E.filter p) (B.filter p) :=
    ⟨by have := b.1; intro x; simp; grind, b.2.1.filter _,
      restrictInd law b p, (restrictInd law b p).trans t.symm⟩
  have ll := left.1
  have rr := right.1
  have allL : r (E.filter p ++ (B.filter q ++ C)) = r (E ++ C) := by
    apply Nat.le_antisymm
    · apply mono law; have := b.1; intro x; simp; grind
    · rw [← b.2.2.2]
      apply mono law; have := b.1; intro x; simp [q]; grind
  have fullR : r (R ++ (B.filter p ++ C)) = r (E ++ C) := by
    rw [right.2.2.2, replacePrefix law pre]
    apply law.ext; intro x; simp; grind
  have loc : Basis r C (E.filter p) L := by
    have hl := left.2.2
    have lo := addBound law (B.filter q) (L ++ C)
    rw [law.ext _ (L ++ (B.filter q ++ C)) (by intro x; simp; grind)] at lo
    have hi := mono law (A := L ++ C) (B := E.filter p ++ C) (by intro x; simp; grind)
    have s := (List.filter_append_perm p B).length_eq
    rw [List.length_append] at s
    have := restrictInd law b q
    have bb := b.2.2
    change r (L ++ (B.filter q ++ C)) = r (B.filter q ++ C) + L.length ∧
      r (L ++ (B.filter q ++ C)) = r (E.filter p ++ (B.filter q ++ C)) at hl
    change (B.filter p).length + (B.filter q).length = B.length at s
    exact ⟨ll,left.2.1,by omega,by omega⟩
  have total : r ((L ++ R) ++ C) = r (E ++ C) := by
    rw [law.ext _ (R ++ (L ++ C)) (by intro x; simp; grind),
        replacePrefix law loc, ← replacePrefix law pre, fullR]
  refine ⟨?_, List.nodup_append.mpr ⟨left.2.1,right.2.1,?_⟩,?_,total⟩
  · intro x; simp; grind
  · intro x; grind
  · rw [List.length_append]
    have := loc.2.2
    have := right.2.2.1
    have := pre.2.2.2
    omega

/-- Each split may use a fresh reference basis. A skip removes a
rank-preserving set, e.g. the trigger. -/
inductive SealPlan (r : List Nat → Nat) : List Nat → List Nat → List Nat → Prop
  | stop {C E H} (base : Basis r C E H) : SealPlan r C E H
  | skip {C E V H} (sub : V ⊆ E) (same : r (V ++ C) = r (E ++ C))
      (child : SealPlan r C V H) : SealPlan r C E H
  | split {C E B L R} (base : Basis r C E B) (p : Nat → Bool)
      (forward : ∀ x y, Exchange r C E B x y → p y = true → p x = true)
      (left : SealPlan r (B.filter (fun x => !p x) ++ C) (E.filter p) L)
      (right : SealPlan r (B.filter p ++ C) (E.filter (fun x => !p x)) R) :
      SealPlan r C E (L ++ R)

theorem sealBasis {C E H : List Nat} (tree : SealPlan r C E H) : Basis r C E H := by
  induction tree with
  | stop base => exact base
  | skip sub same _ ih =>
    exact ⟨fun _ h => sub (ih.1 h),ih.2.1,ih.2.2.1,ih.2.2.2.trans same⟩
  | split base p forward _ _ l h => exact sealGlue law base p forward _ _ l h

end LinearMatroid.Runnable.ExchangeCuts
