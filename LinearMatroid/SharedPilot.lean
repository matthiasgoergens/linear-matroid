import LinearMatroid.LocalAnchor

/-! A bounded menu of supersets for a pilot with unknown exceptions. -/
namespace LinearMatroid.SharedPilot
open ActiveSpan
variable {α ι : Type}

/-- Sweep reported cells grouped by owner, allocating their gains to
owners. Starting at a nonempty base allows prior commitments. -/
def loads (f : Cost α) (x : ι → S α) : S α → List ι → List (ι × Nat)
  | _, [] => []
  | a, i::is => (i, gain f a (x i)) :: loads f x (join a (x i)) is

def endSet (x : ι → S α) (a : S α) (l : List ι) :=
  l.foldl (fun b i => join b (x i)) a

theorem budget (f : Cost α) (x : ι → S α) (a : S α) (l : List ι) :
    f.r (endSet x a l) = f.r a + ((loads f x a l).map Prod.snd).sum := by
  induction l generalizing a with
  | nil => simp [loads,endSet]
  | cons i l ih =>
    have := total f a (x i)
    change f.r (endSet x (join a (x i)) l) = _
    rw [ih]
    simp only [loads,List.map_cons,List.sum_cons]
    omega

/-- The expense beyond a target is bounded by the exceptional loads,
even if individual cells have multiple possible owners. -/
theorem charge (f : Cost α) (x : ι → S α) (a target : S α)
    (bad : ι → Bool) (l : List ι) (sub : inc a target)
    (ok : ∀ i ∈ l, bad i = false → inc (x i) target) :
    f.r (endSet x a l) ≤ f.r target +
      (((loads f x a l).filter fun z => bad z.1).map Prod.snd).sum := by
  induction l generalizing a target with
  | nil => exact Nat.le_trans (f.mono sub) (Nat.le_add_right _ _)
  | cons i l ih =>
    change f.r (endSet x (join a (x i)) l) ≤ _
    have tail := ih (join a (x i)) (join target (x i)) (fun j e => Or.imp_left (sub j) e)
      (fun j m h z e => Or.inl (ok j (by simp [m]) h z e))
    cases e : bad i with
    | false =>
      have eq : join target (x i) = target := by
        funext j
        exact propext ⟨fun h => Or.elim h id (ok i (by simp) e j), Or.inl⟩
      rw [eq] at tail
      simpa [loads,e] using tail
    | true =>
      have := f.dim a target (x i) sub
      have := total f a (x i)
      simp only [loads,List.filter_cons,e,ite_true,List.map_cons,List.sum_cons]
      omega

theorem members (f : Cost α) (x : ι → S α) (a : S α) (l : List ι) :
    (loads f x a l).map Prod.fst = l := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [loads,ih]

theorem small (l : List (ι × Nat)) (h : Nat)
    (ok : ∀ z ∈ l, z.2 ≤ h) :
    (l.map Prod.snd).sum ≤ l.length * h := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have := ih (fun z m => ok z (by simp [m]))
    have := ok i (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem branch (f : Cost α) (x : ι → S α) (a target : S α)
    (bad : ι → Bool) (l : List ι) (sub : inc a target)
    (ok : ∀ i ∈ l, bad i = false → inc (x i) target)
    (d h : Nat) (few : (l.filter bad).length ≤ d)
    (gap : f.r target + d*h < f.r (endSet x a l)) :
    ∃ z ∈ loads f x a l, bad z.1 = true ∧ h < z.2 := by
  apply Classical.byContradiction
  intro no
  have b := charge f x a target bad l sub ok
  let u := (loads f x a l).filter fun z => bad z.1
  have ub := small u h (by
    intro z m
    obtain ⟨g,e⟩ := List.mem_filter.mp m
    exact Nat.le_of_not_gt fun v => no ⟨z,g,e,v⟩)
  have len : u.length ≤ d := by
    rw [← List.length_map (f := Prod.fst)]
    change (((loads f x a l).filter (bad ∘ Prod.fst)).map Prod.fst).length ≤ d
    rw [← List.filter_map, members]
    exact few
  have := Nat.mul_le_mul_right h len
  change f.r (endSet x a l) ≤ f.r target + (u.map Prod.snd).sum at b
  omega

/-- Enlarging the pilot keeps local caps valid and costs at most
the pilot overrun even after combining all the chosen pieces. -/
theorem lift (f : Cost α) (a b u w : S α) (sub : inc a b)
    (e : Nat) (close : f.r b ≤ f.r a + e) :
    gain f b u ≤ gain f a u ∧ f.r (join b w) ≤ f.r (join a w) + e := by
  have := f.dim a b w sub
  exact ⟨smaller f a b u sub,by omega⟩
end LinearMatroid.SharedPilot
