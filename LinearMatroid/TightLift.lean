import LinearMatroid.IdealGap

/-! Worst-case outsider count from a lift saturating the forecast cuts.
The list runs expensive first. -/
namespace LinearMatroid.TightLift
open Classical IdealGap
noncomputable section
variable {α : Type}

def keep (B Y : Mask α) : Mask α := fun x => B x ∨ ¬ Y x

private theorem missing (xs : List α) (B U : Mask α) (x : α)
    (mem : x ∈ xs) (bx : B x) (ux : ¬ U x) :
    hits xs B U + sizeOfMask (fun y => (U y ∨ B y ∧ y ≠ x) ∧ allItems y ∧ ¬ U y) xs <
      sizeOfMask B xs := by
  suffices hits xs B U + sizeOfMask (fun y => (U y ∨ B y ∧ y ≠ x) ∧ allItems y ∧ ¬ U y) xs +
      (if x ∈ xs then 1 else 0) ≤ sizeOfMask B xs by
    simp only [mem, ↓reduceIte] at this
    omega
  clear mem
  induction xs with
  | nil => simp [hits,sizeOfMask,tally]
  | cons y ys ih =>
    simp only [List.mem_cons,hits,sizeOfMask,tally,allItems] at *
    grind

/-- After deleting Y minus B, every common winner survives. A single
saturated cut per common winner suffices. -/
theorem survives (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs)
    (B Y : Mask α) (ind : M.r B = sizeOfMask B xs)
    (x : α) (t : List α) (bx : B x) (fresh : x ∉ t)
    (cut : ∃ U, ¬ U x ∧ hits xs B U = M.r U ∧ ∀ y ∈ t, ¬ Y y → U y) :
    takeItem M (keep B Y) x t := by
  obtain ⟨U,ux,tight,cover⟩ := cut
  let A : Mask α := fun y => U y ∨ B y ∧ y ≠ x
  have small := lip M xs full A U
  have big := HiddenHierarchy.mono M xs full (A := B) (B := add x A)
    (fun y h => by by_cases e : y = x; exact .inl e; exact .inr (.inr ⟨h,e⟩))
  have miss := missing xs B U x (full x) bx ux
  change hits xs B U + sizeOfMask (fun y => A y ∧ allItems y ∧ ¬ U y) xs < _ at miss
  refine ⟨Or.inl bx, Rank.smaller (B := A) ?_ (by omega)⟩
  rintro y ⟨m,b|o⟩
  · exact .inr ⟨b,fun e => fresh (e ▸ m)⟩
  · exact .inl (cover y m o)

def outsiders (M : Rank α) (Y : Mask α) (x : α) (t : List α) :=
  takeItem M allItems x t ∧ ¬ Y x

theorem worst (M : Rank α) (xs : List α) (full : ∀ x, x ∈ xs) (nd : xs.Nodup)
    (B Y : Mask α) (basis : M.r B = M.r allItems) (ind : M.r B = sizeOfMask B xs)
    (cuts : ∀ x t, (∃ a, xs = a ++ x::t) → B x → Y x →
      ∃ U, ¬ U x ∧ hits xs B U = M.r U ∧ ∀ y ∈ t, ¬ Y y → U y) :
    tally (outsiders M Y) xs ≤ sizeOfMask (fun x => B x ∧ ¬ Y x) xs := by
  have aux (ys : List α) (suffix : ∃ a, xs = a ++ ys) (nod : ys.Nodup) :
      tally (outsiders M Y) ys + hits ys B Y ≤ tally (takeItem M (keep B Y)) ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x t ih =>
      obtain ⟨a,e⟩ := suffix
      obtain ⟨fresh,nod⟩ := List.nodup_cons.mp nod
      have h := ih ⟨a ++ [x],by simp [e]⟩ nod
      have s (b : B x) (y : Y x) := survives M xs full B Y ind x t b fresh (cuts x t ⟨a,e⟩ b y)
      have o (w : outsiders M Y x t) : takeItem M (keep B Y) x t :=
        restrict_take (fun _ _ => trivial) (Or.inr w.2) w.1
      simp only [hits,sizeOfMask,tally] at h ⊢
      have no (w : outsiders M Y x t) := w.2
      grind
  have a := aux xs ⟨[],rfl⟩ nd
  rw [greedy_rank] at a
  have m := HiddenHierarchy.mono M xs full (A := seen (keep B Y) xs)
    (B := allItems) (fun _ _ => trivial)
  have s := splitCount xs B Y
  simp only [allItems,true_and] at s
  omega

end
end LinearMatroid.TightLift
