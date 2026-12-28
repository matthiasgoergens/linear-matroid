import Std

/-! FIVE_PATHS.md. Degree accounting for a deletion followed by
suppressions. The reserve pays for all components, including when
a regular graph splits into several more regular graphs. -/
namespace LinearMatroid.FivePaths

def wt (d : Nat) : Nat :=
  if d ≤ 2 then 0 else if d = 3 then 10 else if d = 4 then 15 else 3*d+4

def cost (d : Nat) := wt d - wt (d-1)
def bonus (d : Nat) := if d = 4 then 5 else if d = 5 then 1 else 0
def base (d : Nat) := if d ≤ 4 then 12 else if d = 5 then 7 else 6
def reserve (d : Nat) (reg : Bool) := base d - if reg then bonus d else 0

theorem edgeRate (d : Nat) : 5 * wt d ≤ 19 * d := by
  unfold wt; grind

theorem mono {i j : Nat} (h : i ≤ j) : wt i ≤ wt j := by
  unfold wt; grind

theorem margins {i d : Nat} (lo : 3 ≤ i) (hi : i ≤ d) :
    cost d + (if i < d then bonus d else 0) ≤ cost i := by
  unfold cost wt bonus
  grind

theorem regular (d : Nat) (lo : 3 ≤ d) :
    40 ≤ wt d + d * cost d + bonus d := by
  by_cases h : d ≤ 5
  · have : d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  have : cost d = 3 := by unfold cost wt; grind
  rw [this]; unfold wt; grind

theorem charges (d : Nat) (l : List Nat) (bounds : ∀ i ∈ l, 3 ≤ i ∧ i ≤ d) :
    l.length * cost d + (if l.any (· < d) then bonus d else 0) ≤
      (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := bounds i (by simp)
    have h := margins a.1 a.2
    specialize ih (fun j m => bounds j (by simp [m]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.any_cons,
      Bool.or_eq_true,decide_eq_true_eq,List.map_cons,List.sum_cons]
    grind

/-- The centre and its neighbours alone pay for a deletion, except
for the indicated regular-component allowance. -/
theorem step (d : Nat) (reg : Bool) (l : List Nat) (lo : 3 ≤ d)
    (arity : l.length = d) (bounds : ∀ i ∈ l, 3 ≤ i ∧ i ≤ d)
    (boundary : reg = false → ∃ i ∈ l, i < d) :
    40 + reserve d reg ≤ wt d + (l.map cost).sum + base d := by
  have a := charges d l bounds
  rw [arity] at a
  have b := regular d lo
  cases reg with
  | true =>
    unfold reserve bonus base at *
    grind
  | false =>
    have h : l.any (· < d) = true := List.any_eq_true.mpr (by simpa using boundary rfl)
    rw [ite_eq_left h] at a
    simp [reserve]
    omega

structure Core where
  d : Nat
  reg : Bool
  mass : Nat
  lo : 3 ≤ d
  enough : 40 ≤ mass

def Core.saved (v : Core) := reserve v.d v.reg

theorem savedBounds (v : Core) : 6 ≤ v.saved ∧ v.saved ≤ 12 := by
  unfold Core.saved reserve base bonus
  grind

theorem below (v : Core) (d : Nat)
    (le : v.d ≤ d) (ordinary : v.d = d → v.reg = false) :
    base d ≤ v.saved := by
  have := v.lo
  unfold Core.saved reserve base bonus
  grind

/-- A step certificate records only local degree changes and the children
remaining after all degree-at-most-two eliminations. -/
structure Transition (v : Core) (cs : List Core) where
  nbr : List Nat
  arity : nbr.length = v.d
  bounds : ∀ i ∈ nbr, 3 ≤ i ∧ i ≤ v.d
  boundary : v.reg = false → ∃ i ∈ nbr, i < v.d
  loss : (cs.map Core.mass).sum + wt v.d + (nbr.map cost).sum ≤ v.mass
  noGrowth : ∀ c ∈ cs, c.d ≤ v.d
  empty : cs = [] → 52 ≤ v.mass
  /- No neighbour can survive in a regular child of the same degree. -/
  vanished : ∀ c, cs = [c] → c.d = v.d → c.reg = true →
    c.mass + wt v.d + (nbr.map wt).sum ≤ v.mass

theorem ten (l : List Nat) (h : ∀ i ∈ l, 3 ≤ i) :
    10*l.length ≤ (l.map wt).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have a := mono (h i (by simp))
    specialize ih (fun j m => h j (by simp [m]))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    change 10 ≤ wt i at a
    omega

theorem split (v : Core) (cs : List Core) (t : Transition v cs) :
    40 + v.saved + (cs.map Core.mass).sum ≤ v.mass + (cs.map Core.saved).sum := by
  have h := step v.d v.reg t.nbr v.lo t.arity t.bounds t.boundary
  have loss := t.loss
  change 40 + v.saved ≤ _ at h
  have sv := savedBounds v
  cases cs with
  | nil => have := t.empty rfl; simp; omega
  | cons c rest =>
    cases rest with
    | cons u us =>
      have a := savedBounds c
      have b := savedBounds u
      have : base v.d ≤ 12 := by unfold base; grind
      simp only [List.map_cons,List.sum_cons] at *
      omega
    | nil =>
      have le := t.noGrowth c (by simp)
      by_cases special : c.d = v.d ∧ c.reg = true
      · have gone := t.vanished c rfl special.1 special.2
        have n := ten t.nbr (fun i m => (t.bounds i m).1)
        rw [t.arity] at n
        have a := savedBounds c
        have b := v.lo
        have big : 40 + reserve v.d v.reg ≤ wt v.d + 10*v.d + reserve c.d c.reg := by
          rw [special.1,special.2]
          unfold reserve base bonus wt
          grind
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
        unfold Core.saved at *
        omega
      · have a := below c v.d le (by grind)
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at *
        omega

/-- Process all components. A finished component needs no paid deletion. -/
inductive Run : List Core → Nat → Prop where
  | done : Run [] 0
  | finish {v : Core} {rest k} : Run rest k → Run (v :: rest) k
  | pay {v : Core} {cs rest k} : Transition v cs →
      Run (cs ++ rest) k → Run (v :: rest) (k+1)

theorem account {l k} (r : Run l k) :
    40*k + (l.map Core.saved).sum ≤ (l.map Core.mass).sum := by
  induction r with
  | done => simp
  | @finish v rest k _ ih =>
    have a := v.enough
    have b := savedBounds v
    simp only [List.map_cons,List.sum_cons]
    omega
  | @pay v cs rest k t _ ih =>
    have h := split v cs t
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem rate {l k} (r : Run l k) (degs : List Nat) (m : Nat)
    (start : (l.map Core.mass).sum ≤ (degs.map wt).sum)
    (handshake : degs.sum = 2*m) : 100*k ≤ 19*m := by
  have h := account r
  have b : ∀ ds : List Nat, 5 * (ds.map wt).sum ≤ 19 * ds.sum := by
    intro ds
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have := edgeRate d
      simp only [List.map_cons,List.sum_cons]
      omega
  specialize b degs
  omega

end LinearMatroid.FivePaths
