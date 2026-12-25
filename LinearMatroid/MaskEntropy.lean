import LinearMatroid.SlackGraph
import LinearMatroid.HardSplits
import LinearMatroid.LocalCut
import LinearMatroid.SquareRepair

/-! Finite cost accounting in MASK_ENTROPY.md and SUBSORT.md.
All probabilities here use rational arithmetic. -/
namespace LinearMatroid.MaskEntropy

/-- At fixed outside T, l is the rank increment of the whole block,
v is the average rank increment of its random subset and u the
subset's expected size. Separation uses integrality of l. -/
theorem alternatives (l v u : Rat)
    (rank : v ≤ l) (card : v ≤ u)
    (sep : 1 ≤ 4*(l-u) ∨ 1 ≤ 4*(u-l)) :
    0 ≤ l-v ∧ 0 ≤ u-v ∧ 1 ≤ 4*((l-v)+(u-v)) := by grind

/-- Sum over outside contexts without choosing a different guess
in each context. Coordinates are probability, yes charge, no charge. -/
theorem mix (xs : List (Rat × Rat × Rat))
    (ok : ∀ x ∈ xs, 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧
      1 ≤ 4*(x.2.1+x.2.2)) :
    let y := (xs.map fun x => x.1*x.2.1).sum
    let n := (xs.map fun x => x.1*x.2.2).sum
    0 ≤ y ∧ 0 ≤ n ∧ (xs.map Prod.fst).sum ≤ 4*(y+n) := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    obtain ⟨p,a,b,h⟩ := ok x (by simp)
    specialize ih (fun i hi => ok i (by simp [hi]))
    have := Rat.mul_nonneg p a
    have := Rat.mul_nonneg p b
    have := Rat.mul_nonneg p (show 0 ≤ 4*(x.2.1+x.2.2)-1 by grind)
    simp only [List.map_cons,List.sum_cons]
    grind

/-- The potential at each prefix of already decoded answers. -/
abbrev Value := List Bool → Rat

def guess (v : Value) (p : List Bool) : Bool :=
  decide (v (true::p) ≤ v (false::p))

def encode (v : Value) (p : List Bool) : List Bool → List Bool
| [] => []
| x::xs => (x != guess v p) :: encode v (x::p) xs

def decode (v : Value) (p : List Bool) : List Bool → List Bool
| [] => []
| e::es =>
    let x := e != guess v p
    x :: decode v (x::p) es

theorem replay (v : Value) (p xs : List Bool) :
    decode v p (encode v p xs) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have inv : ((x != guess v p) != guess v p) = x := by
      cases x <;> cases guess v p <;> rfl
    simp only [encode,decode,inv,ih]

def errors : List Bool → Rat
| [] => 0
| b::bs => (if b then 1 else 0) + errors bs

theorem forecast (v : Value) (p xs : List Bool)
    (ok : ∀ q, q.length < p.length + xs.length →
      v q ≤ v (true::q) ∧ v q ≤ v (false::q) ∧
      1 ≤ 4*((v (true::q)-v q)+(v (false::q)-v q))) :
    errors (encode v p xs) ≤ 8*(v (xs.reverse ++ p)-v p) := by
  induction xs generalizing p with
  | nil => simp [encode,errors]; grind
  | cons x xs ih =>
    have a := ok p (by simp)
    specialize ih (x::p) (fun q h => ok q (by simp only [List.length_cons] at *; omega))
    have one : (if x != guess v p then (1 : Rat) else 0) ≤ 8*(v (x::p)-v p) := by
      cases x <;> simp [guess] <;> split <;> grind
    simp only [encode,errors,List.reverse_cons,List.append_assoc,List.singleton_append]
    grind

/-- Discarding coordinates and changing the prediction on the rest.
The two error variables dominate opposite marginal changes. -/
theorem drift (p q err : Rat) (prob : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1)
    (diff : q-p ≤ err ∧ p-q ≤ err) :
    Posterior.var q ≤ Posterior.var p + err := by
  unfold Posterior.var
  by_cases h : p ≤ q
  · have := Rat.mul_nonneg (show 0 ≤ q-p by grind) (show 0 ≤ p+q by grind)
    grind
  · have := Rat.mul_nonneg (show 0 ≤ p-q by grind) (show 0 ≤ 2-p-q by grind)
    grind

/-- Entropy accounting, given binary entropy bounds for the
edge bits and each representative in chain order. -/
theorem cover (z m small large edge entropy : Rat)
    (many : z*m ≤ entropy) (edges : 4*edge ≤ z*m)
    (chain : entropy ≤ small+large+edge) (low : 4*large ≤ z*m) :
    z*m ≤ 2*small := by grind

/-- One median level with large joint conditional entropy. -/
theorem high_mass (z n h high : Rat) (rich : 2*z*n ≤ h)
    (subadd : h ≤ high+z*n) : z*n ≤ high := by grind

/-- Net comparison budget at a high node after paying for its own
sorting and repair. Units are scaled by the induction coefficient. -/
theorem local_saving (W child m z loss scale overhead : Rat)
    (nonneg : 0 ≤ scale)
    (shrink : 2*child + z*m ≤ 2*W + 2*loss)
    (small : 6*loss ≤ z*m)
    (repair : 6*overhead ≤ z*m*scale) :
    child*scale + overhead + z*m*scale/6 ≤ W*scale := by
  have := Rat.mul_nonneg (show 0 ≤ 3*W-3*child-z*m by grind) nonneg
  grind

end LinearMatroid.MaskEntropy

namespace LinearMatroid.MaskEntropy

variable {α : Type} (mono : Bool → α) (v : List α → Rat)

/-- The transcript records the entire subset of each block. Charge only
a wrong prediction on an all-in or all-out block. -/
def charged (p : List α) (x : α) : Prop :=
  if v (mono true :: p) ≤ v (mono false :: p) then x = mono false else x = mono true

open Classical in
noncomputable def pureMistakes (p : List α) : List α → Rat
| [] => 0
| x :: xs => (if charged mono v p x then 1 else 0) + pureMistakes (x::p) xs

open Classical in
theorem mixed_forecast (p xs : List α)
    (ok : ∀ q, q.length < p.length + xs.length →
      (∀ x, v q ≤ v (x::q)) ∧
      1 ≤ 4*((v (mono true::q)-v q)+(v (mono false::q)-v q))) :
    pureMistakes mono v p xs ≤ 8*(v (xs.reverse ++ p)-v p) := by
  induction xs generalizing p with
  | nil => simp [pureMistakes]; grind
  | cons x xs ih =>
    obtain ⟨inc, gap⟩ := ok p (by simp)
    specialize ih (x::p) (fun q h => ok q (by simp only [List.length_cons] at *; omega))
    have one : (if charged mono v p x then (1 : Rat) else 0) ≤ 8*(v (x::p)-v p) := by
      have := inc x
      split
      · rename_i h
        unfold charged at h
        split at h <;> subst x <;> grind
      · grind
    simp only [pureMistakes,List.reverse_cons,List.append_assoc,List.singleton_append]
    grind

/-- x = βtK, y = wK. The grid loss is absorbed, even when s = 0. -/
theorem absorb_grid (x y s : Rat) (width : 1000*y = x)
    (bound : x ≤ 96*(s+y)) (slack : 0 ≤ s) : x ≤ 107*s := by grind

/-- Apply the entropy cutoff three times to the fourth moment. -/
theorem fourth_cutoff (θ u : Rat) (hu : 0 ≤ u) (h : u ≤ θ) :
    θ*u*u*u ≤ θ*θ*θ*θ := by
  have ht : 0 ≤ θ := by grind
  have hu2 := Rat.mul_nonneg hu hu
  have ht2 := Rat.mul_nonneg ht ht
  have pos : 0 ≤ θ-u := by grind
  have a := Rat.mul_nonneg (Rat.mul_nonneg ht hu2) pos
  have b := Rat.mul_nonneg (Rat.mul_nonneg ht2 hu) pos
  have c := Rat.mul_nonneg (Rat.mul_nonneg ht2 ht) pos
  grind

end LinearMatroid.MaskEntropy

namespace LinearMatroid.MaskEntropy

/-- Counts partitioned by membership in the two input and two output
bases. Containment turns symmetric differences into count differences. -/
theorem switch_charge (b c p q e : Nat) (balance : p+q=b+c)
    (contain : p=b+e ∨ c=p+e) :
    2*e ≤ (p-q + (q-p)) + (b-c + (c-b)) := by omega

/-- Sum of mask slacks is unchanged at each layer. The ideal wiring
preserves distance, so only the repair cost of this layer is added. -/
theorem switch_layers (budget : Rat) (err : Nat → Rat)
    (start : err 0 = 0)
    (step : ∀ i, err (i+1) ≤ err i + budget) (h : Nat) :
    err h ≤ h * budget := by
  induction h with
  | zero => simp [start]
  | succ i ih =>
    have := step i
    rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide]
    grind

end LinearMatroid.MaskEntropy
