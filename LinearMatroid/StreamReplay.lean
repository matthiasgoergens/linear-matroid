import LinearMatroid.GroupReplay

/-! Independent accounting per view without assuming joint independence.
The chain rule, source projection and code bounds are analytic inputs. -/
namespace LinearMatroid.StreamReplay

/-- If every stream has expected witness count below two, their
combined suffix cannot have the required size. -/
theorem owner {ι : Type} (ids : List ι) (a t p : ι → Rat) (d : Rat)
    (pos : 0 < d) (mass : (ids.map t).sum = d)
    (budget : 4 * (ids.map a).sum ≤ 1)
    (fit : ∀ i ∈ ids, 1 ≤ d * a i * p i)
    (nn : ∀ i ∈ ids, 0 ≤ t i) (rates : ∀ i ∈ ids, 0 < p i) :
    ∃ i ∈ ids, 2 ≤ t i * p i := by
  apply Classical.byContradiction; intro bad
  have each (i : ι) (hi : i ∈ ids) : t i ≤ 2 * d * a i := by
    have h : t i * p i < 2 := by
      have h : ¬ 2 ≤ t i * p i := fun e => bad ⟨i,hi,e⟩
      grind
    have g := fit i hi
    have r := rates i hi
    have z := nn i hi
    apply Classical.byContradiction; intro no
    have := Rat.mul_nonneg (show 0 ≤ p i by grind) (show 0 ≤ t i - 2*d*a i by grind)
    grind
  have add (xs : List ι) (sub : xs ⊆ ids) :
      (xs.map t).sum ≤ 2 * d * (xs.map a).sum := by
    induction xs with
    | nil => simp <;> grind
    | cons i xs ih =>
      have h := each i (sub (by simp))
      specialize ih (fun _ m => sub (by simp [m]))
      simp only [List.map_cons,List.sum_cons]
      grind
  have total := add ids (fun _ h => h)
  have := Rat.mul_nonneg (show 0 ≤ d by grind)
    (show 0 ≤ 1 - 4 * (ids.map a).sum by grind)
  grind

/-- Per node on a transcript tree, charge the difference of the original
entropy and the entropy conditioned on the selected stream. -/
theorem route {α ι : Type} (nodes : List α) (ids : List ι)
    (h privateH : α → Rat) (ownerOf : α → ι) (gain : α → ι → Rat)
    (ok : ∀ x ∈ nodes, ownerOf x ∈ ids)
    (nn : ∀ x ∈ nodes, ∀ i ∈ ids, 0 ≤ gain x i)
    (step : ∀ x ∈ nodes, h x ≤ privateH x + gain x (ownerOf x)) :
    (nodes.map h).sum ≤ (nodes.map privateH).sum +
      (ids.map fun i => (nodes.map fun x => gain x i).sum).sum := by
  induction nodes with
  | nil =>
    have z (l : List ι) : (l.map (fun _ => (0 : Rat))).sum = 0 := by
      induction l with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]; grind
    simp [z] <;> grind
  | cons x xs ih =>
    have aux (ys : List ι) (sub : ys ⊆ ids) :
        (ys.map fun i => (gain x i + (xs.map fun z => gain z i).sum)).sum =
          (ys.map (gain x)).sum + (ys.map fun i => (xs.map fun z => gain z i).sum).sum ∧
        0 ≤ (ys.map (gain x)).sum ∧
        (ownerOf x ∈ ys → gain x (ownerOf x) ≤ (ys.map (gain x)).sum) := by
      induction ys with
      | nil => simp <;> grind
      | cons i ys ind =>
        have a := nn x (by simp) i (sub (by simp))
        specialize ind (fun _ m => sub (by simp [m]))
        simp only [List.map_cons,List.sum_cons,List.mem_cons]
        grind
    have e := aux ids (fun _ m => m)
    have l := e.2.2 (ok x (by simp))
    have r := step x (by simp)
    specialize ih (fun z m => ok z (by simp [m])) (fun z m => nn z (by simp [m]))
      (fun z m => step z (by simp [m]))
    simp only [List.map_cons,List.sum_cons]
    rw [e.1]
    grind

/-- The common advice is part of H. Its cost enters only once. -/
theorem squeeze (v q f hits H privateCost gain fees overhead latent : Rat)
    (output : v-q ≤ H + latent) (pivots : 8*q ≤ 8*f+v)
    (coverage : 39*v ≤ 64*hits+240*f)
    (replay : privateCost ≤ v-hits+overhead)
    (chain : H ≤ privateCost+gain) (info : 4*gain ≤ H+4*fees) :
    17*v ≤ 64*(fees+overhead)+48*latent+288*f := by grind

end LinearMatroid.StreamReplay

namespace LinearMatroid.StreamReplay
/-- If the mean fraction of witnesses in one projection is at least
2a, the chance of covering at least fraction a is at least a. -/
theorem enough (xs : List Rat) (w : Rat → Rat) (a : Rat)
    (pos : 0 ≤ a) (weights : ∀ x ∈ xs, 0 ≤ w x)
    (cap : ∀ x ∈ xs, x ≤ 1) (total : (xs.map w).sum = 1)
    (mean : 2*a ≤ (xs.map (fun x => w x * x)).sum) :
    a ≤ (xs.map (fun x => if a ≤ x then w x else 0)).sum := by
  have h (ys : List Rat) (sub : ys ⊆ xs) :
      (ys.map (fun x => w x * x)).sum ≤ a * (ys.map w).sum +
      (ys.map (fun x => if a ≤ x then w x else 0)).sum := by
    induction ys with
    | nil => simp <;> grind
    | cons x ys ih =>
      have n := weights x (sub (by simp))
      have c := cap x (sub (by simp))
      specialize ih (fun _ m => sub (by simp [m]))
      simp only [List.map_cons,List.sum_cons]
      split
      · have := Rat.mul_nonneg n (show 0 ≤ a+1-x by grind)
        grind
      · have := Rat.mul_nonneg n (show 0 ≤ a-x by grind)
        grind
  have r := h xs (fun _ m => m)
  rw [total] at r
  grind

/-- Amplify k independent trials with hit chance at least a. The
inequality (1-a)^k ≤ 1/(1+ka) avoids logarithms. -/
theorem amplify (a : Rat) (k : Nat) (lo : 0 ≤ a) (hi : a ≤ 1) :
    (1+(k : Rat)*a) * (1-a)^k ≤ 1 := by
  induction k with
  | zero => simp <;> grind
  | succ k ih =>
    have n : 0 ≤ (k : Rat) := by exact Rat.natCast_nonneg
    have p : 0 ≤ (1-a)^k := by exact Rat.pow_nonneg (by grind)
    have g := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1+(k : Rat) by grind)
      (Rat.mul_nonneg lo lo)) p
    rw [Rat.pow_succ, Rat.natCast_add]
    grind

end LinearMatroid.StreamReplay
