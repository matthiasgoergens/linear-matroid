import Std

/-! Interpolation at zero for the mask rank bound. -/
namespace LinearMatroid.MaskInterpolation
open Lean.Grind
variable {F : Type} [Field F]

def poly : List F → F → F
  | [], _ => 1
  | a::r, z => (a-z) * poly r z

def sample : List F → (F → F) → F
  | [], _ => 0
  | b::c, f => f b + b * sample c (fun z => (f z - f b)/(b-z))

theorem localize (c : List F) (f g : F → F) (h : ∀ z ∈ c, f z = g z) :
    sample c f = sample c g := by
  induction c generalizing f g with
  | nil => rfl
  | cons b c ih =>
    have hb := h b (by simp)
    simp only [sample,hb]
    rw [ih _ (fun z => (g z - g b)/(b-z)) (by intro z hz; rw [h z (by simp [hz])])]

theorem linear (c : List F) (a : F) (f g : F → F) :
    sample c (fun z => a * f z + g z) = a * sample c f + sample c g := by
  induction c generalizing f g with
  | nil => simp only [sample]; grind
  | cons b c ih =>
    simp only [sample]
    have eq : (fun z => (a*f z+g z-(a*f b+g b))/(b-z)) =
        (fun z => a*((f z-f b)/(b-z)) + (g z-g b)/(b-z)) := by
      funext z
      simp only [Field.div_eq_mul_inv]
      grind
    rw [eq, ih]
    grind

theorem zero (c : List F) : sample c (fun _ => 0) = 0 := by
  have := linear c 1 (fun _ => 0) (fun _ => 0)
  simp only [show (1:F)*0+0=0 by grind] at this
  grind

theorem step (a b : F) (c : List F) (f : F → F) (h : b ∉ c) :
    sample (b::c) (fun z => (a-z)*f z) =
      (a-b)*sample (b::c) f + b * sample c f := by
  have eq : (fun z => (a-z)*f z) =
      (fun z => (a-b)*f z + (b-z)*f z) := by funext z; grind
  rw [eq, linear]
  suffices sample (b::c) (fun z => (b-z)*f z) = b * sample c f by rw [this]
  rw [sample]
  have e : (b-b)*f b = 0 := by grind
  rw [e]
  have same : ∀ z ∈ c, ((b-z)*f z-0)/(b-z) = f z := by
    intro z hz
    have ne : b-z ≠ 0 := by grind
    have := Field.mul_inv_cancel ne
    rw [Field.div_eq_mul_inv]
    grind
  rw [localize c _ f same]
  grind

theorem shorter (r c : List F) (nd : c.Nodup) (h : r.length < c.length) :
    sample c (poly r) = poly r 0 := by
  induction r generalizing c with
  | nil =>
    cases c with
    | nil => simp at h
    | cons b c =>
      have e : (fun z => ((1:F)-1)/(b-z)) = (fun _ => 0) := by
        funext z; rw [Field.div_eq_mul_inv]; grind
      simp only [sample,poly,e,zero]
      grind
  | cons a r ih =>
    cases c with
    | nil => simp at h
    | cons b c =>
      have hc : r.length < c.length := by simpa using h
      change sample (b::c) (fun z => (a-z)*poly r z) = (a-0)*poly r 0
      rw [step _ _ _ _ (List.nodup_cons.mp nd).1, ih _ nd (by simp; omega),
        ih c (List.nodup_cons.mp nd).2 hc]
      grind

theorem interpolate (r c : List F) (nd : c.Nodup) (h : r.length = c.length) :
    sample c (poly r) = poly r 0 - poly c 0 := by
  induction r generalizing c with
  | nil =>
    have : c = [] := by simpa using h.symm
    subst c
    simp only [sample,poly]
    grind
  | cons a r ih =>
    cases c with
    | nil => simp at h
    | cons b c =>
      have hc : r.length = c.length := by simpa using h
      change sample (b::c) (fun z => (a-z)*poly r z) =
        (a-0)*poly r 0 - (b-0)*poly c 0
      rw [step _ _ _ _ (List.nodup_cons.mp nd).1, shorter r _ nd (by simp; omega),
        ih c (List.nodup_cons.mp nd).2 hc]
      grind

theorem root (r : List F) (x : F) (hx : x ∈ r) : poly r x = 0 := by
  induction r with
  | nil => simp at hx
  | cons a r ih =>
    rw [poly]
    rcases List.mem_cons.mp hx with e|e
    · grind
    · rw [ih e]; grind

end LinearMatroid.MaskInterpolation
