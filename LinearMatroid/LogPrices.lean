import LinearMatroid.ConePrices

/-! Algebra for the positive-price wave argument. The density,
derivatives, integrations and duality remain external. -/
namespace LinearMatroid.LogPrices
open GaussianCut
variable {ι : Type}
private theorem sq (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have a : 0 ≤ -x := by grind
  have := Rat.mul_nonneg a a
  grind

/-- Weighted Cauchy, with a = inverse price and b = priced distance. -/
theorem cauchy (is : List ι) (a b : ι → Rat) :
    sm is (fun i => a i*b i) * sm is (fun i => a i*b i) ≤
      sm is (fun i => a i*a i) * sm is (fun i => b i*b i) := by
  have aux (l : List ι) (x y : Rat) :
      0 ≤ x*x*sm l (fun i => b i*b i) + y*y*sm l (fun i => a i*a i) -
        2*x*y*sm l (fun i => a i*b i) := by
    induction l with
    | nil => simp [sm] <;> grind
    | cons i l ih =>
      have := sq (x*b i-y*a i)
      simp only [sm,List.map_cons,List.sum_cons] at ih ⊢
      grind
  induction is with
  | nil => simp [sm] <;> grind
  | cons i l ih =>
    have h := aux l (a i) (b i)
    simp only [sm,List.map_cons,List.sum_cons] at h ih ⊢
    grind

/-- z_i = -z a_i and z_ii = z (2 a_i - a_i^2).
For g = (1-z)^2 this is g_ii + (1+2 logρ_i)g_i. -/
def term (z a v : Rat) :=
  2*z*z*a*a - 2*(1-z)*z*(2*a-a*a) + (1+2*v)*2*(1-z)*z*a

theorem single (z a v : Rat) (hz : 0 ≤ z) (uz : z ≤ 1)
    (ha : 0 ≤ a) (ua : a ≤ 1) (hv : v ≤ 3) :
    term z a v ≤ (2*z*z + 12*(1-z)*z)*a := by
  have h := Rat.mul_nonneg (Rat.mul_nonneg hz ha) (show 0 ≤ 1-a by grind)
  have g := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hz ha)
    (show 0 ≤ 1-z by grind)) (show 0 ≤ 3-v by grind)
  unfold term
  grind

theorem barrier (is : List ι) (a v : ι → Rat) (z rate : Rat)
    (hz : 0 ≤ z) (uz : z ≤ 1) (hr : rate ≤ 12)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, v i ≤ 3)
    (mass : sm is a = 1) :
    rate*(1-z)*(1-z) + sm is (fun i => term z (a i) (v i)) ≤ 18 := by
  have aux (l : List ι) (h : sm l a ≤ 1) :
      sm l (fun i => term z (a i) (v i)) ≤ (2*z*z + 12*(1-z)*z)*sm l a := by
    induction l with
    | nil => simp [sm] <;> grind
    | cons i l ih =>
      have nn := sm_pos l a ha
      have hi := ha i
      simp only [sm,List.map_cons,List.sum_cons] at *
      specialize ih (by grind)
      have := single z (a i) (v i) hz uz hi (by grind) (hv i)
      grind
  have budget := aux is (by grind)
  rw [mass] at budget
  have p := Rat.mul_nonneg (show 0 ≤ 12-rate by grind) (sq (1-z))
  have q := Rat.mul_nonneg hz (show 0 ≤ 1-z by grind)
  grind
end LinearMatroid.LogPrices
