import LinearMatroid.GaussianCut

/-! The dyadic charging argument from SCALE_BARRIER.md, over rationals. -/
namespace LinearMatroid.ScaleBarrier
open GaussianCut

def fee (x u : Rat) := if u ≤ x then u else x*x/u
def reserve (x u : Rat) := if u ≤ x then 2*u else 4*x-2*(x*x/u)

theorem step (x u : Rat) (hx : 0 ≤ x) (hu : 0 < u) :
    fee x u + reserve x (u/2) ≤ reserve x u := by
  have a := Rat.div_mul_cancel (a := x*x) (b := u) (by grind)
  have b := Rat.div_mul_cancel (a := x*x) (b := u/2) (by grind)
  have c := Rat.mul_nonneg hx hx
  suffices h : (fee x u + reserve x (u/2))*u ≤ reserve x u*u by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_pos (show 0 < fee x u + reserve x (u/2) - reserve x u by grind) hu
    grind
  by_cases e : u ≤ x
  · simp [fee,reserve,e,show u/2 ≤ x by grind]; grind
  by_cases f : u/2 ≤ x
  · have := Rat.mul_nonneg (show 0 ≤ u-x by grind) (show 0 ≤ 3*x-u by grind)
    simp only [fee,reserve,e,f,↓reduceIte]; grind
  simp only [fee,reserve,e,f,↓reduceIte]; grind

theorem bounds (x u : Rat) (hx : 0 ≤ x) (hu : 0 < u) :
    0 ≤ reserve x u ∧ reserve x u ≤ 4*x := by
  have a := Rat.div_mul_cancel (a := x*x) (b := u) (by grind)
  have b := Rat.mul_nonneg hx hx
  by_cases e : u ≤ x
  · simp only [reserve, e, ↓reduceIte]; grind
  have c := Rat.mul_nonneg hx (show 0 ≤ u-x by grind)
  have d : 0 ≤ x*x/u := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_pos (show 0 < -(x*x/u) by grind) hu
    grind
  have k : x*x/u ≤ x := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_pos (show 0 < x*x/u-x by grind) hu
    grind
  simp only [reserve,e,↓reduceIte]; grind

def paid (xs : List Rat) (u : Rat) (n : Nat) : Prop :=
  ∀ j : Nat, j < n → 1 ≤ sm xs (fun x => fee x (u/2^j))

theorem bill (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) (n : Nat) (u : Rat)
    (hu : 0 < u) (p : paid xs u n) : (n : Rat) ≤ sm xs (fun x => reserve x u) := by
  induction n generalizing u with
  | zero =>
    change (0 : Rat) ≤ _
    clear p
    induction xs with
    | nil => simp [sm] <;> grind
    | cons x xs ih =>
      have := ih (by grind)
      have := (bounds x u (hx x (by simp)) hu).1
      simp only [sm,List.map_cons,List.sum_cons] at *
      grind
  | succ n ih =>
    have a := p 0 (by omega)
    simp at a
    rw [show u/1 = u by grind] at a
    have b := ih (u/2) (by grind) (by
      intro j hj
      have := p (j+1) (by omega)
      rw [Rat.pow_succ, Rat.div_def, Rat.inv_mul_rev, ← Rat.mul_assoc] at this
      exact this)
    suffices h : sm xs (fun x => fee x u) + sm xs (fun x => reserve x (u/2)) ≤
        sm xs (fun x => reserve x u) by grind
    clear a b p ih
    induction xs with
    | nil => simp [sm] <;> grind
    | cons x xs ih =>
      have := ih (by grind)
      have := step x u (hx x (by simp)) hu
      simp only [sm,List.map_cons,List.sum_cons] at *
      grind

theorem barrier (xs : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x) (n : Nat) (u : Rat)
    (hu : 0 < u) (p : paid xs u n) : (n : Rat) ≤ 4*xs.sum := by
  have a := bill xs hx n u hu p
  suffices h : sm xs (fun x => reserve x u) ≤ 4*xs.sum by grind
  clear a p
  induction xs with
  | nil => simp [sm] <;> grind
  | cons x xs ih =>
    have := ih (by grind)
    have := (bounds x u (hx x (by simp)) hu).2
    simp only [sm,List.map_cons,List.sum_cons] at *
    grind

end LinearMatroid.ScaleBarrier
