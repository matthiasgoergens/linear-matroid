import Std

/-! The fractional port matching and loss estimates in ROUTE_TIMES.md. -/
namespace LinearMatroid.RoutePorts
variable {α : Type}

def mass (ports : List α) (f : α → Rat) := (ports.map f).sum

def support (ports : List α) (f : α → Rat) : Rat :=
  (ports.map fun i => if 0 < f i then (1 : Rat) else 0).sum

theorem capacity (ports : List α) (f : α → Rat)
    (cap : ∀ i ∈ ports, f i ≤ 1) : mass ports f ≤ support ports f := by
  unfold mass support
  induction ports with
  | nil => simp
  | cons i xs ih =>
    have a := cap i List.mem_cons_self
    specialize ih (fun j h => cap j (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, List.sum_cons]
    split <;> grind

/-- Remaining arrivals and departures have equal mass. If both
supports are large there is a permitted augmentation. -/
theorem defect (ports : List α) (link : α → α → Prop) (limit : Rat)
    (hit : ∀ a b : α → Rat, limit ≤ support ports a → limit ≤ support ports b →
      ∃ i ∈ ports, ∃ j ∈ ports, link i j ∧ 0 < a i ∧ 0 < b j)
    (a b : α → Rat)
    (left : ∀ i ∈ ports, a i ≤ 1) (right : ∀ i ∈ ports, b i ≤ 1)
    (balance : mass ports a = mass ports b)
    (stop : ∀ i ∈ ports, ∀ j ∈ ports, link i j → 0 < a i → ¬ 0 < b j) :
    mass ports a < limit := by
  have h := capacity ports a left
  have g := capacity ports b right
  apply Classical.byContradiction
  intro big
  obtain ⟨i,hi,j,hj,e,p,q⟩ := hit a b (by grind) (by grind)
  exact stop i hi j hj e p q

/-- Each variable may carry arbitrary load split among incident ports. -/
theorem combine (vertices : List α) (loss degree : α → Rat) (T : Rat)
    (bound : ∀ v ∈ vertices, T * loss v ≤ degree v) :
    T * mass vertices loss ≤ mass vertices degree := by
  unfold mass
  induction vertices with
  | nil => simp
  | cons v xs ih =>
    have h := bound v List.mem_cons_self
    specialize ih (fun u hu => bound u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Filter oversized tables and long routes after joining the flows. -/
theorem survive (sources kept defectMass large long B T budget : Rat)
    (pos : 0 < T) (cover : sources ≤ kept + defectMass + large + long)
    (a : T * defectMass ≤ B) (b : T * large ≤ B) (c : T * long ≤ B)
    (allow : 3 * B ≤ T * budget) : sources ≤ kept + budget := by
  have := Rat.mul_nonneg (show 0 ≤ T by grind)
    (show 0 ≤ kept + defectMass + large + long - sources by grind)
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos pos (show 0 < sources - (kept + budget) by grind)
  grind

end LinearMatroid.RoutePorts
