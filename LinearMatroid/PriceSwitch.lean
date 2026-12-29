import Std

/-! Finite accounting behind PRICE_SWITCH.md. The Gaussian estimates
enter as bounds on the energy weights and their row and column sums. -/
namespace LinearMatroid.PriceSwitch

/-- The two forced outcomes of a *single* comparison. -/
theorem info (a b t u v : Rat) (weights : 0 ≤ t ∧ t ≤ a ∧ t ≤ b)
    (rates : 0 ≤ u ∧ 0 ≤ v ∧ 2 ≤ u+v) :
    2*t ≤ a*u+b*v := by
  have := Rat.mul_nonneg (show 0 ≤ a-t by grind) rates.1
  have := Rat.mul_nonneg (show 0 ≤ b-t by grind) rates.2.1
  have := Rat.mul_nonneg weights.1 (show 0 ≤ u+v-2 by grind)
  grind

/-- A set of partners chosen in advance. The event flipping i in
one specified direction pays at most eps per named symmetric partner. -/
theorem escape (probs : List Rat) (eps mass kept : Rat)
    (cap : ∀ x ∈ probs, x ≤ eps)
    (cover : mass ≤ kept + probs.sum) :
    mass ≤ kept + probs.length * eps := by
  suffices probs.sum ≤ (probs.length : Rat) * eps by grind
  clear cover
  induction probs with
  | nil => simp
  | cons x xs ih =>
    have := cap x (by simp)
    specialize ih (fun y m => cap y (by simp [m]))
    simp only [List.sum_cons,List.length_cons,Rat.natCast_add]
    grind

structure Edge where
  src : Nat
  dst : Nat
  energy : Rat
  prob : Rat

def covered (v : Nat) (e : Edge) : Rat :=
  (if e.src = v then e.energy else 0) + (if e.dst = v then e.energy else 0)

def charge (vs : List Nat) (es : List Edge) : Rat :=
  (vs.map fun v => (es.map (covered v)).sum).sum

theorem addEdge (vs : List Nat) (e : Edge) (es : List Edge) :
    charge vs (e::es) = (vs.map (fun v => covered v e)).sum + charge vs es := by
  induction vs with
  | nil => simp [charge]; decide +kernel
  | cons x xs ih =>
    simp only [charge,List.map_cons,List.sum_cons] at *
    grind

theorem hit (vs : List Nat) (e : Edge) (nn : 0 ≤ e.energy)
    (touch : e.src ∈ vs ∨ e.dst ∈ vs) :
    e.energy ≤ (vs.map (fun v => covered v e)).sum := by
  have pos (ws : List Nat) : 0 ≤ (ws.map (fun v => covered v e)).sum := by
    induction ws with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,covered] at *
      grind
  induction vs with
  | nil => simp at touch
  | cons x xs ih =>
    have := pos xs
    simp only [List.mem_cons] at touch
    simp only [List.map_cons,List.sum_cons]
    by_cases h : e.src = x ∨ e.dst = x
    · unfold covered at *
      grind
    · specialize ih (by grind)
      unfold covered at *
      grind

/-- The endpoints of a maximal matching cover the large entries.
Small entries are charged in proportion to joint change probability. -/
theorem split (vs : List Nat) (es : List Edge) (t rate : Rat)
    (hr : 0 ≤ rate)
    (ok : ∀ e ∈ es, 0 ≤ e.energy ∧ 0 ≤ e.prob ∧
      (e.prob < t → e.energy ≤ rate * e.prob) ∧
      (t ≤ e.prob → e.src ∈ vs ∨ e.dst ∈ vs)) :
    (es.map Edge.energy).sum ≤ rate * (es.map Edge.prob).sum + charge vs es := by
  induction es with
  | nil => induction vs <;> simp [charge] at * <;> grind
  | cons e es ih =>
    obtain ⟨a,b,c,d⟩ := ok e (by simp)
    specialize ih (fun y m => ok y (by simp [m]))
    have p : 0 ≤ (vs.map (fun v => covered v e)).sum := by
      clear ih ok d
      induction vs with
      | nil => simp
      | cons x xs h =>
        simp only [List.map_cons,List.sum_cons,covered] at *
        grind
    have h : e.energy ≤ rate * e.prob + (vs.map (fun v => covered v e)).sum := by
      by_cases l : e.prob < t
      · have := c l
        grind
      · have := hit vs e a (d (by grind))
        have := Rat.mul_nonneg hr b
        grind
    rw [addEdge]
    simp only [List.map_cons,List.sum_cons]
    grind

theorem cap (vs : List Nat) (es : List Edge) (k : Rat)
    (bound : ∀ v ∈ vs, (es.map (covered v)).sum ≤ k/2) :
    charge vs es ≤ (vs.length : Rat) * k/2 := by
  induction vs with
  | nil => simp [charge]; decide +kernel
  | cons x xs ih =>
    have := bound x (by simp)
    specialize ih (fun y m => bound y (by simp [m]))
    simp only [charge,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add] at *
    grind

end LinearMatroid.PriceSwitch
