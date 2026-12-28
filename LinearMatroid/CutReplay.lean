import LinearMatroid.LoadReplay

/-! Variation certificates for the hidden block decoder. Each entry
represents one visit on the public path of a fixed label. -/
namespace LinearMatroid.CutReplay

def mag (x : Rat) := if x < 0 then -x else x

structure Visit where
  score : Rat
  charge : Rat

def variation (p : Rat) : List Visit → Rat
  | [] => 0
  | a :: l => mag (a.score - p) + variation a.score l

def mass (l : List Visit) := (l.map Visit.charge).sum
def dot (l : List Visit) := (l.map fun a => a.score * a.charge).sum

def balanced : List Visit → Prop
  | [] => True
  | a :: l => mag (mass (a :: l)) ≤ 1 ∧ balanced l

theorem product (x y : Rat) (h : mag y ≤ 1) : mag (x*y) ≤ mag x := by
  have hy : 0 ≤ 1+y ∧ 0 ≤ 1-y := by grind [mag]
  by_cases hx : 0 ≤ x
  · have := Rat.mul_nonneg hx hy.1
    have := Rat.mul_nonneg hx hy.2
    grind [mag]
  · have hx' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hx' hy.1
    have := Rat.mul_nonneg hx' hy.2
    grind [mag]

theorem telescope (l : List Visit) (h : balanced l) (p : Rat) :
    mag (dot l - p * mass l) ≤ variation p l := by
  induction l generalizing p with
  | nil => simp [dot, mass, variation, mag] <;> grind
  | cons a l ih =>
    rw [balanced] at h
    have tail := ih h.2 a.score
    have step := product (a.score-p) _ h.1
    have eq : dot (a::l) - p * mass (a::l) =
        (dot l - a.score * mass l) + (a.score-p) * mass (a::l) := by
      simp only [dot, mass, List.map_cons, List.sum_cons]
      grind
    rw [variation, eq]
    grind [mag]

/-- Before moving, the stored ordinate u has residual u-p. A fresh
ordinate v is only needed outside the tolerance window at q. -/
theorem roundStep (p q u v : Rat)
    (rule : (v = u ∧ mag (u-q) ≤ 2) ∨ (2 < mag (u-q) ∧ mag (v-q) ≤ 1/2)) :
    mag (v-q) ≤ 2 ∧ mag (v-u) + 2 * mag (v-q) ≤
      2 * mag (u-p) + 2 * mag (q-p) := by
  grind [mag]

/-- Entries are signed according to the side of the symmetric difference. -/
theorem margin (l : List (Rat × Rat))
    (close : ∀ a ∈ l, mag (a.2 - 4*a.1) ≤ 2)
    (gap : (l.length : Rat) ≤ (l.map Prod.fst).sum) :
    2 * (l.length : Rat) ≤ (l.map Prod.snd).sum := by
  suffices h : 4 * (l.map Prod.fst).sum ≤
      (l.map Prod.snd).sum + 2 * (l.length : Rat) by grind
  clear gap
  induction l with
  | nil => simp <;> grind
  | cons a l ih =>
    have ha := close a (by simp)
    have hl := ih (fun x hx => close x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    grind [mag]

/-- h = tn, q = t(R+T), z = tT. -/
theorem obstruction (h q z V : Rat) (hn : 0 ≤ h)
    (cost : 1048576*q ≤ 128*h + 16*V + 2097152*z)
    (rare : 1024*z ≤ h) (fail : h < 128*q) :
    256*h < V ∧ 64*(h+6*q) < V := by grind

end LinearMatroid.CutReplay
