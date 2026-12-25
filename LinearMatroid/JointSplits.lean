import Std

namespace LinearMatroid.JointSplits

/-- Budget along a sequence of expected potential changes.
repair is the entropy cost of the displaced labels. -/
structure Step where
  info : Rat
  repair : Rat

inductive Run : Rat → List Step → Rat → Prop
| nil (p) : Run p [] p
| next {p q r : Rat} {s : Step} {ss : List Step}
    (pay : q+s.info ≤ p+s.repair) (tail : Run q ss r) :
    Run p (s::ss) r

theorem budget {p r ss} (h : Run p ss r) :
    r + (ss.map Step.info).sum ≤ p + (ss.map Step.repair).sum := by
  induction h with
  | nil => simp
  | next pay tail ih =>
    simp only [List.map_cons,List.sum_cons]
    grind

/-- Likelihood ratio bound for a mixture of channels, one edge
at a time. Each pair stores weighted probabilities at neighbours. -/
theorem channel (xs : List (Rat × Rat))
    (edge : ∀ x ∈ xs, x.1 ≤ 3*x.2) :
    (xs.map Prod.fst).sum ≤ 3*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := edge x (by simp)
    have := ih (fun y hy => edge y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    grind

/-- In the three-group example conditional inclusion in X is one
half or (1-h)/2. Z has unchanged conditional inclusion. -/
theorem gadget (d h : Rat) :
    let p := (1/2 + (1-h)/2)/2
    let g := 2*d*((1/2-p)*(1/2-p) + ((1-h)/2-p)*((1-h)/2-p))
    let slack := d-2*d*p
    g = d*h*h/4 ∧ slack = d*h/2 ∧ slack*slack = d*g := by
  dsimp
  constructor
  · grind
  constructor <;> grind

/-- With h=1/d the mean deficit stays fixed as the information
tends to zero. No ratio K can work for all dimensions. -/
theorem obstruction (d h K : Rat) (unit : d*h = 1)
    (pos : 0 < h) (large : 2*K < d) :
    K*h < 1/2 := by
  have := Rat.mul_lt_mul_of_pos_right large pos
  grind

end LinearMatroid.JointSplits

namespace LinearMatroid.JointSplits

/-- Multiplication by group sizes clears denominators. Conditional
probabilities in X are a,b. Z has the same mean count under either bit. -/
theorem fair (d h a b : Rat) (unit : d*h = 1)
    (ha : (2*d-1)*a = d) (hb : (2*d-1)*b = d*(1-h)) :
    (2*d-1)*(a+b) = 2*d-1 ∧
    2*(d*(1-h)+2*d*h) = 2*d+2 ∧
    (2*d-1)*(a-1/2) = 1/2 ∧ (2*d-1)*(b-1/2) = -(1/2) := by
  grind

end LinearMatroid.JointSplits
