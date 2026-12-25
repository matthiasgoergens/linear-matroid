import LinearMatroid.PivotalGraph
import LinearMatroid.ReleaseGap

/-! Accounting for all the partners of one label over its slice path. -/
namespace LinearMatroid.PivotalTree
variable {α : Type}

/-- Conditioning on the partner's bit gives a lower bound on
disagreement, since each bit has mass at least h. -/
theorem observe (h z f g f' g' d₀ d₁ : Rat) (pos : 0 ≤ h)
    (mass : h ≤ z ∧ h ≤ 1-z)
    (zero : 0 ≤ d₀ ∧ f-f' ≤ d₀) (one : 0 ≤ d₁ ∧ g'-g ≤ d₁) :
    h*h*((g'-f')-(g-f)) ≤ h*((1-z)*d₀+z*d₁) := by
  have := Rat.mul_nonneg (show 0 ≤ 1-z-h by grind) zero.1
  have := Rat.mul_nonneg (show 0 ≤ z-h by grind) one.1
  have := Rat.mul_nonneg pos (show 0 ≤ d₀+d₁-((g'-f')-(g-f)) by grind)
  have := Rat.mul_le_mul_of_nonneg_left (show h*((g'-f')-(g-f)) ≤ (1-z)*d₀+z*d₁ by grind) pos
  grind

def total (xs : List α) (f : α → Rat) := (xs.map f).sum

def rise (a b : Rat) := max (b*b-a*a) 0

theorem step (xs : List α) (a b : α → Rat) (d : Rat) (hd : 0 ≤ d)
    (ok : ∀ i ∈ xs, 0 ≤ a i ∧ 0 ≤ b i ∧ b i - a i ≤ d) :
    total xs (fun i => rise (a i) (b i)) ≤ 2*d*total xs b := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    obtain ⟨p,q,r⟩ := ok i (by simp)
    specialize ih (fun j hj => ok j (by simp [hj]))
    have t : rise (a i) (b i) ≤ 2*d*b i := by
      have := Rat.mul_nonneg hd q
      have := Rat.mul_nonneg (show 0 ≤ d-(b i-a i) by grind) q
      have sq : 0 ≤ (b i-a i)*(b i-a i) := by
        by_cases h : a i ≤ b i
        · exact Rat.mul_nonneg (by grind) (by grind)
        · have := Rat.mul_nonneg (show 0 ≤ a i-b i by grind) (show 0 ≤ a i-b i by grind)
          grind
      unfold rise
      grind
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

/-- A path of rows. d is the integrated probability of a membership
change divided by the square of the window width. -/
inductive Path (xs : List α) : (α → Rat) → List (α → Rat) → Rat → Prop
| stop (a) : Path xs a [] 0
| next {a b rest d cost} (pos : 0 ≤ d)
    (ok : ∀ i ∈ xs, 0 ≤ a i ∧ 0 ≤ b i ∧ b i - a i ≤ d)
    (mass : total xs b ≤ 1) (tail : Path xs b rest cost) :
    Path xs a (b :: rest) (d+cost)

def peak (a : α → Rat) (rows : List (α → Rat)) (i : α) : Rat :=
  match rows with
  | [] => a i * a i
  | b :: rest => max (a i * a i) (peak b rest i)

theorem peak_ge (a : α → Rat) (rows : List (α → Rat)) (i : α) :
    a i * a i ≤ peak a rows i := by cases rows <;> simp [peak] <;> grind

theorem path_bound {xs : List α} {a rows cost} (p : Path xs a rows cost) :
    total xs (peak a rows) ≤ total xs (fun i => a i*a i) + 2*cost := by
  induction p with
  | stop => simp [peak,total]; grind
  | @next a b rest d cost pos ok mass _ ih =>
    have s := step xs a b d pos ok
    have := Rat.mul_nonneg pos (show 0 ≤ 1-total xs b by grind)
    suffices ∀ ys : List α, total ys (peak a (b :: rest)) +
        total ys (fun i => b i*b i) ≤ total ys (fun i => a i*a i) +
        total ys (peak b rest) + total ys (fun i => rise (a i) (b i)) by
      specialize this xs
      grind
    intro ys
    induction ys with
    | nil => simp [total]; grind
    | cons i ys hy =>
      have pi := peak_ge b rest i
      have loc : peak a (b :: rest) i + b i*b i ≤
          a i*a i + peak b rest i + rise (a i) (b i) := by
        rw [peak, rise]
        grind
      simp only [total,List.map_cons,List.sum_cons] at hy ⊢
      grind

end LinearMatroid.PivotalTree

namespace LinearMatroid.PivotalTree

/-- Trimming costs at most four window lengths. The two conditional
span integrals can each increase by at most one length. -/
theorem approximate (q w removed absent present h : Rat)
    (trim : 0 ≤ removed ∧ removed ≤ 4*h)
    (lo : 0 ≤ absent ∧ absent ≤ h)
    (hi : 0 ≤ present ∧ present ≤ h)
    (shift : w = q-removed+present-absent) :
    q-5*h ≤ w ∧ w ≤ q+h := by grind

/-- Turn an edge on at 16h and off at 8h. One completed rise
from the low state costs at least 40h² of positive variation. -/
theorem reset (h q r a b : Rat) (pos : 0 ≤ h)
    (low : q ≤ 8*h) (high : 16*h ≤ r)
    (before : 0 ≤ a ∧ a ≤ q+h) (after : r-5*h ≤ b) :
    40*h*h ≤ b*b-a*a := by
  have := Rat.mul_nonneg (show 0 ≤ 9*h-a by grind) (show 0 ≤ 9*h+a by grind)
  have := Rat.mul_nonneg (show 0 ≤ b-11*h by grind) (show 0 ≤ b+11*h by grind)
  grind

/-- Every insertion can spend the current rise and the stored credit.
While active there is no credit. While inactive, cap credit at 40h². -/
def credit (cap floor x : Rat) (active : Bool) : Rat :=
  if active then 0 else min cap (max (x-floor) 0)

theorem amortise (cap floor x y : Rat) (a b : Bool)
    (nonneg : 0 ≤ cap)
    (add : a = false → b = true → floor+cap ≤ y)
    (drop : a = true → b = false → y ≤ floor) :
    (if !a && b then cap else 0) + credit cap floor y b ≤
      credit cap floor x a + max (y-x) 0 := by
  cases a <;> cases b <;> simp [credit] at * <;> grind

/-- Rank losses over a whole tree telescope for both endpoint masks. -/
inductive Bill : Nat → Nat → Prop
| leaf (budget : Nat) : Bill budget 0
| split {budget l r a b cost : Nat}
    (left : Bill l a) (right : Bill r b)
    (price : cost+l+r ≤ budget) : Bill budget (cost+a+b)

theorem telescope {budget cost : Nat} (t : Bill budget cost) :
    cost ≤ budget := by
  induction t with
  | leaf => omega
  | split _ _ _ ih₁ ih₂ => omega

end LinearMatroid.PivotalTree
