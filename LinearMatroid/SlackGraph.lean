import LinearMatroid.MaskLayers

/-! A single fractional pairing controlled by all rank slacks.
Use common integer units for finite probability tables. -/
namespace LinearMatroid.SlackGraph
open Classical Freeze MaskLayers
noncomputable section
variable {α : Type}

/-- Conditional means on a product rectangle. Twice the submodularity
gap of resampling variance is the mean squared mixed difference.
Here a,b,c,d are the four conditional means on two independent
draws of each of the two disjoint groups of variables. -/
theorem rectangle (a b c d : Int) :
    2 * ((a-b)^2 + (a-c)^2 + (d-b)^2 + (d-c)^2) =
    (a-d)^2 * 2 + (b-c)^2 * 2 + (a-b-c+d)^2 * 2 := by
  grind

/-- Route variance in a fixed coordinate order. -/
def route (h : Mask α → Nat) (P : Mask α) : List α → List (α × Nat)
  | [] => []
  | x::xs => (x,h (add x P) - h P) :: route h (add x P) xs

def mass (A : Mask α) (l : List (α × Nat)) : Nat :=
  (l.map (fun p => if A p.1 then p.2 else 0)).sum

def finish (P : Mask α) (xs : List α) : Mask α :=
  fun x => P x ∨ x ∈ xs

theorem route_bound (h : Mask α → Nat) (sub : Submod h)
    (mono : ∀ A B, Sub A B → h A ≤ h B) (P A : Mask α) (xs : List α) :
    mass A (route h P xs) + h (meet P A) ≤ h (meet (finish P xs) A) := by
  induction xs generalizing P with
  | nil => simp [route,mass,show finish P [] = P by funext z; simp [finish]]
  | cons x xs ih =>
    have e : finish P (x::xs) = finish (add x P) xs := by
      funext z; simp [finish,add]; grind
    rw [e]
    specialize ih (add x P)
    by_cases hx : A x
    · have eq : join P (meet (add x P) A) = add x P := by
        funext z; simp [join,meet,add]; grind
      have eq' : meet P (meet (add x P) A) = meet P A := by
        funext z; simp [meet,add]; grind
      have b := sub P (meet (add x P) A)
      rw [eq,eq'] at b
      have := mono P (add x P) (by unfold Sub add; grind)
      simp only [mass,route,List.map_cons,List.sum_cons,hx,ite_true] at *
      omega
    · have eq : meet (add x P) A = meet P A := by
        funext z; simp [meet,add]; grind
      rw [eq] at ih
      simpa [route,mass,hx] using ih

theorem route_total (h : Mask α → Nat)
    (mono : ∀ A B, Sub A B → h A ≤ h B) (P : Mask α) (xs : List α) :
    mass (fun _ => True) (route h P xs) + h P = h (finish P xs) := by
  induction xs generalizing P with
  | nil => simp [route,mass,show finish P [] = P by funext z; simp [finish]]
  | cons x xs ih =>
    have e : finish P (x::xs) = finish (add x P) xs := by
      funext z; simp [finish,add]; grind
    rw [e]
    specialize ih (add x P)
    have := mono P (add x P) (by unfold Sub add; grind)
    simp [route,mass] at *
    omega

/-- If two completions lie between common lower and upper sets,
a change from false to true inside A costs a missing upper winner
and a change outside costs a surplus over the lower winners. -/
theorem pay (inside before after lower upper : Bool)
    (hi : inside → after → upper) (lo : ¬ inside → lower → before) :
    (if !before && after then 1 else 0 : Nat) ≤
      if inside then (if upper && !before then 1 else 0)
      else (if !lower && after then 1 else 0) := by
  cases inside <;> cases before <;> cases after <;> simp_all

/-- At a uniform own key an event of threshold t differs from
the fixed coin p on |t-p| of the interval. Average over t, using
p = E t and an independent threshold u. -/
theorem threshold (t u : Int) (d : Int) (sign : d = 1 ∨ d = -1) :
    d*(t-u) ≤ max (t-u) (u-t) := by grind

/-- Greedy extraction of a matching. A chosen edge exhausts at
most one unit across its two endpoints (each has degree ≤ 1/2). -/
theorem packed (n cost bad matching : Nat)
    (covered : n ≤ matching + bad) (expensive : bad ≤ cost) :
    n ≤ matching + cost := by omega
end
end LinearMatroid.SlackGraph

namespace LinearMatroid.SlackGraph
open Classical Freeze MaskLayers
noncomputable section
variable {α : Type}

/-- The same row works for all cuts. Resample coordinates outside
the block first, routing the full conditional variance to those
coordinates. P is the set excluded by the cut, here the empty mask. -/
theorem row (h : Mask α → Nat) (sub : Submod h)
    (mono : ∀ A B, Sub A B → h A ≤ h B)
    (zero : h (fun _ => False) = 0) (xs : List α) :
    ∃ l : List (α × Nat),
      mass (fun _ => True) l = h (fun x => x ∈ xs) ∧
      (∀ A, mass A l ≤ h A) ∧
      (∀ x, x ∉ xs → mass (fun y => y = x) l = 0) := by
  let P : Mask α := fun _ => False
  refine ⟨route h P xs, ?_, ?_, ?_⟩
  · have t := route_total h mono P xs
    have e : finish P xs = fun x => x ∈ xs := by funext x; simp [finish,P]
    simpa [e,show h P = 0 from zero] using t
  · intro A
    have b := route_bound h sub mono P A xs
    have u := mono (meet (finish P xs) A) A (fun _ he => he.2)
    omega
  · intro x out
    have b := route_bound h sub mono P (fun y => y = x) xs
    have e : meet (finish P xs) (fun y => y = x) = P := by
      funext z; simp [finish,P,meet]; grind
    rw [e,show h P = 0 from zero] at b
    omega

end
end LinearMatroid.SlackGraph
